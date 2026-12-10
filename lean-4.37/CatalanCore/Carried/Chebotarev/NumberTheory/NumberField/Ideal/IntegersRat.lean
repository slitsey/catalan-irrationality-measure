/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti c30e47e9292789d0adcc1e8e491a42a13bafa15a, Apache-2.0.
The rational norm declarations and their norm-transport proofs are unchanged.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Frobenius
public import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.PrimesAbove

public section

open IsDedekindDomain
open scoped NumberField

namespace Ideal

variable {R R' : Type*} [CommRing R] [CommRing R'] [IsDedekindDomain R] [IsDedekindDomain R']

/-- The absolute norm is invariant under transporting an ideal backwards along an isomorphism of
Dedekind domains.  Use this to move a norm computation to whichever of two identified rings it is
easier to carry out in. -/
@[simp]
theorem absNorm_comap_of_ringEquiv (e : R ≃+* R') (I : Ideal R') :
    absNorm (Ideal.comap e I) = absNorm I := by
  obtain rfl | hI := eq_or_ne I ⊥
  · simp [Ideal.comap_bot_of_injective _ e.injective]
  have hI' : Ideal.comap e I ≠ ⊥ :=
    fun h ↦ hI (Ideal.eq_bot_of_comap_eq_bot' (f := e.toRingHom) e.surjective h)
  rw [absNorm_of_ne_bot hI', absNorm_of_ne_bot hI,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ e (Ideal.map_comap_eq_self_of_equiv e I).symm)

/-- The absolute norm is invariant under transporting an ideal forwards along an isomorphism of
Dedekind domains.  This is the form to use when the ideal is given on the source side. -/
@[simp]
theorem absNorm_map_of_ringEquiv (e : R ≃+* R') (I : Ideal R) :
    absNorm (I.map e) = absNorm I := by
  rw [← Ideal.comap_symm]
  exact absNorm_comap_of_ringEquiv e.symm I

end Ideal

/-- The structure map `ℤ → 𝓞 ℚ` is the inverse of `Rat.ringOfIntegersEquiv`. -/
theorem Rat.algebraMap_int_ringOfIntegers_eq :
    algebraMap ℤ (𝓞 ℚ) = (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) :=
  Subsingleton.elim _ _

/-- The structure map `ℤ → 𝓞 ℚ` is bijective. -/
theorem Rat.algebraMap_int_ringOfIntegers_bijective : Function.Bijective (algebraMap ℤ (𝓞 ℚ)) :=
  Rat.algebraMap_int_ringOfIntegers_eq ▸ Rat.ringOfIntegersEquiv.symm.bijective

namespace Ideal

section Ring

variable {S : Type*} [Ring S] [Algebra (𝓞 ℚ) S]

/-- The ideal of `𝓞 ℚ` below an ideal `P` is the image of the ideal of `ℤ` below `P`. -/
-- Not a `simp` lemma: it would rewrite the left-hand sides of `absNorm_under_ringOfIntegers_rat`
-- and `card_quot_under_ringOfIntegers_rat` out of simp normal form (`simpNF`).
theorem under_ringOfIntegers_rat_eq_map (P : Ideal S) :
    P.under (𝓞 ℚ) = (P.under ℤ).map (algebraMap ℤ (𝓞 ℚ)) := by
  rw [← under_under (A := ℤ) (B := 𝓞 ℚ) P]
  exact (map_comap_of_surjective _ Rat.algebraMap_int_ringOfIntegers_bijective.surjective _).symm

/-- The absolute norm of the ideal of `𝓞 ℚ` below `P` is that of the ideal of `ℤ` below `P`. -/
@[simp]
theorem absNorm_under_ringOfIntegers_rat (P : Ideal S) :
    absNorm (P.under (𝓞 ℚ)) = absNorm (P.under ℤ) := by
  rw [under_ringOfIntegers_rat_eq_map, Rat.algebraMap_int_ringOfIntegers_eq]
  exact absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv.symm _

/-- The residue rings of `𝓞 ℚ` and of `ℤ` below `P` have the same number of elements. -/
@[simp]
theorem card_quot_under_ringOfIntegers_rat (P : Ideal S) :
    Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = Nat.card (ℤ ⧸ P.under ℤ) := by
  rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← absNorm_apply, ← absNorm_apply,
    absNorm_under_ringOfIntegers_rat]


end Ring

section CommRing

variable {S : Type*} [CommRing S] [Algebra (𝓞 ℚ) S]

/-- **Frobenius elements over `𝓞 ℚ` and over `ℤ` are the same.** An element `σ` is an arithmetic
Frobenius at `Q` relative to the base ring `𝓞 ℚ` exactly when it is one relative to `ℤ`. -/
@[simp]
theorem isArithFrobAt_ringOfIntegers_rat_iff {G : Type*} [Monoid G] [MulSemiringAction G S]
    [SMulCommClass G (𝓞 ℚ) S] (σ : G) (Q : Ideal S) :
    IsArithFrobAt (𝓞 ℚ) σ Q ↔ IsArithFrobAt ℤ σ Q := by
  simp only [IsArithFrobAt, AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply,
    card_quot_under_ringOfIntegers_rat]



end CommRing

end Ideal


namespace Rat.HeightOneSpectrum

open IsDedekindDomain

/-- The absolute norm of a height-one prime of `𝓞 ℚ` is the rational prime generating its image
in `ℤ`. -/
@[simp]
theorem absNorm_asIdeal (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [← Ideal.absNorm_map_of_ringEquiv (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← span_natGenerator, Ideal.absNorm_span_singleton]
  simp

/-- The absolute norm of a height-one prime of `𝓞 ℚ` is a prime number. -/
theorem prime_absNorm_asIdeal (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  simpa [absNorm_asIdeal] using prime_natGenerator v

/-- A natural number belongs to a rational prime ideal exactly when its norm divides it. -/
@[simp]
theorem natCast_mem_iff_absNorm_asIdeal_dvd (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ} :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ Ideal.absNorm v.asIdeal ∣ n := by
  rw [absNorm_asIdeal, natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
    ← Ideal.mem_comap,
    Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective]

/-- An integer belongs to a rational prime ideal exactly when its norm divides it.

Not `@[simp]`: simp normalizes the left-hand side with the general
`IsDedekindDomain.HeightOneSpectrum.intCast_mem_asIdeal_iff`, stated with `rationalPrimeBelow`;
this is its form over `𝓞 ℚ` with the absolute norm, matching
`natCast_mem_iff_absNorm_asIdeal_dvd`. -/
theorem intCast_mem_iff_absNorm_asIdeal_dvd (v : HeightOneSpectrum (𝓞 ℚ)) {n : ℤ} :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ (Ideal.absNorm v.asIdeal : ℤ) ∣ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp [Int.natCast_dvd_natCast]

/-- An ideal lying over a height-one prime `v` of `𝓞 ℚ` also lies over the ideal of `ℤ`
generated by the rational prime of `v`. -/
theorem liesOver_span_absNorm (v : HeightOneSpectrum (𝓞 ℚ)) {S : Type*} [CommRing S]
    [Algebra (𝓞 ℚ) S] (Q : Ideal S) [Q.LiesOver v.asIdeal] :
    Q.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) := by
  have hpQ : ((Ideal.absNorm v.asIdeal : ℕ) : S) ∈ Q := by
    simpa using (Ideal.mem_of_liesOver Q v.asIdeal _).mp
      ((natCast_mem_iff_absNorm_asIdeal_dvd v).mpr dvd_rfl)
  have : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨prime_absNorm_asIdeal v⟩
  have hne : Ideal.under ℤ Q ≠ ⊤ := by
    rw [← Ideal.under_under (A := ℤ) (B := 𝓞 ℚ) Q, ← Q.over_def v.asIdeal]
    exact Ideal.comap_ne_top _ v.isPrime.ne_top
  rw [Ideal.liesOver_iff]
  refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime _) hne ?_
  simpa [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap] using hpQ

/-- Every rational prime is the absolute norm of a height-one prime of `𝓞 ℚ`. -/
theorem exists_absNorm_eq {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal = p :=
  let ⟨v, hv⟩ := (primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp⟩
  ⟨v, (absNorm_asIdeal v).trans (congrArg Subtype.val hv)⟩

end Rat.HeightOneSpectrum
