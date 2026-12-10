/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.FieldTheory.GaloisGroups.FrobeniusOrbits
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.RootReduction
public import CatalanCore.Carried.Chebotarev.RingTheory.Polynomial.FactorDegrees
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Perfect

set_option autoImplicit true

public section

open Polynomial Ideal
open scoped NumberField

namespace TauCeti.NumberField

variable {M : Type*} [Field M] [NumberField M] {f : ℤ[X]} {p : ℕ} [Fact p.Prime]

open scoped Classical in
/-- **Dedekind's theorem.** Let `f` be a monic integer polynomial which is squarefree modulo the
prime `p`, and let `M` be a number field in which `f` splits. If `σ ∈ Gal(M/ℚ)` is an arithmetic
Frobenius at a prime `Q` of `𝓞 M` over `p`, then the permutation of the roots of `f` in `M`
induced by `σ` has, counting fixed points, cycle lengths the degrees of the irreducible factors
of `f` modulo `p`, with multiplicity. -/
theorem fullCycleType_galActionHom_restrict_eq_factorDegrees (hf : f.Monic)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod p))))
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits)]
    (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})]
    {σ : M ≃ₐ[ℚ] M} (hσ : IsArithFrobAt ℤ σ Q) :
    (Gal.galActionHom (f.map (Int.castRingHom ℚ)) M
      (Gal.restrict (f.map (Int.castRingHom ℚ)) M σ)).fullCycleType = f.factorDegrees p := by
  classical
  have hp : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hQ : Q ≠ ⊥ := ne_bot_of_liesOver_of_ne_bot hp Q
  have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ inferInstance
  let := Quotient.field Q
  have : Finite (𝓞 M ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  have hpQ : (p : 𝓞 M) ∈ Q := by
    have h : ((p : ℤ) : 𝓞 M) ∈ Q := mem_of_liesOver Q (span {(p : ℤ)}) _ |>.mp
      (mem_span_singleton_self _)
    exact_mod_cast h
  have : CharP (𝓞 M ⧸ Q) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk Q), Quotient.eq_zero_iff_mem]
    exact hpQ
  let := ZMod.algebra (𝓞 M ⧸ Q) p
  have : Algebra.IsAlgebraic (ZMod p) (𝓞 M ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨hsplit, e, he⟩ :=
    splits_and_exists_rootSet_equiv_of_separable_map hf
      (PerfectField.separable_iff_squarefree.mpr hsq) Fact.out (Ideal.Quotient.mk Q)
  have : Fact _ := ⟨hsplit⟩
  rw [factorDegrees_def, ← Equiv.Perm.fullCycleType_permCongr e]
  -- Match the concrete `ZMod` decision procedure with the classical one in the finite-field API.
  rw [show ZMod.decidableEq p = Classical.decEq (ZMod p) from Subsingleton.elim _ _]
  refine FiniteField.fullCycleType_eq_map_natDegree_normalizedFactors (𝓞 M ⧸ Q) hsq _ fun z => ?_
  obtain ⟨x, rfl⟩ := e.surjective z
  have hx : IsIntegral ℤ (x : M) := ⟨f, hf, by
    have h := aeval_eq_zero_of_mem_rootSet x.property
    rwa [aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ M).comp (Int.castRingHom ℚ)) (algebraMap ℤ M)] at h⟩
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 M, algebraMap (𝓞 M) M y = x :=
    ⟨_, IsIntegralClosure.algebraMap_mk' _ _ hx⟩
  have hσy : algebraMap (𝓞 M) M (σ • y) =
      (Gal.galActionHom _ M (Gal.restrict _ M σ) x : M) := by
    rw [NumberField.algebraMap_smul_eq_apply, hy, Gal.galActionHom_restrict]
  rw [Equiv.permCongr_apply, e.symm_apply_apply, he _ _ hσy, he x y hy, ZMod.card,
    ← map_pow, Ideal.Quotient.eq]
  have h := hσ y
  rwa [← LiesOver.over (P := Q) (p := span {(p : ℤ)}), Int.card_ideal_quot] at h


attribute [local instance] Gal.splits_ℚ_ℂ



end TauCeti.NumberField
