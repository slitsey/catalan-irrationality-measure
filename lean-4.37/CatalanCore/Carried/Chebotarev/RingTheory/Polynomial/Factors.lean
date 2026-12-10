/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit true


public section

namespace Polynomial

open UniqueFactorizationMonoid

variable {K : Type*} [Field K] {f : K[X]}

/-- The distinct monic irreducible factors of `f`, as an index type.

This is *not* defined via `normalizedFactors` (which would require `DecidableEq K`); the
predicate is spelled in the order of `Polynomial.mem_normalizedFactors_iff`, which is therefore
the characterization of membership in `normalizedFactors f`. -/
abbrev Factors (f : K[X]) : Type _ := {p : K[X] // Irreducible p ∧ p.Monic ∧ p ∣ f}

namespace Factors

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.property.1

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.property.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.property.2.2

lemma ne_zero (p : f.Factors) : (p : K[X]) ≠ 0 := p.irreducible.ne_zero



lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (Polynomial.mem_normalizedFactors_iff hf).mpr hp).injective

/-- For a nonzero squarefree polynomial, its normalized factors list its distinct monic
irreducible factors exactly once. -/
lemma normalizedFactors_eq_map_univ_val [Fintype f.Factors] [DecidableEq K]
    (hsq : Squarefree f) :
    normalizedFactors f = Finset.univ.val.map (Subtype.val : f.Factors → K[X]) := by
  have hf := hsq.ne_zero
  refine (Multiset.Nodup.ext
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf).1 hsq)
    (Finset.univ.nodup.map Subtype.val_injective)).2 fun p => ?_
  rw [Polynomial.mem_normalizedFactors_iff hf, Multiset.mem_map]
  exact ⟨fun hp => ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩, fun ⟨q, _, hq⟩ => hq ▸ q.property⟩

/-- The zero polynomial has infinitely many distinct monic irreducible factors, since every monic
irreducible polynomial divides it. -/
instance infinite_zero : Infinite (0 : K[X]).Factors := by
  classical
  refine Infinite.of_not_fintype fun hfin : Fintype (0 : K[X]).Factors ↦ ?_
  -- Euclid's argument: `X` times the product of the factors, plus one, has a new factor.
  set S : Finset K[X] := (Finset.univ : Finset (0 : K[X]).Factors).image Subtype.val
  have hSm : ∀ q ∈ S, q.Monic := fun q hq ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hq
    exact Factors.monic q
  have hPdeg : 0 < (X * ∏ q ∈ S, q).natDegree := by
    rw [monic_X.natDegree_mul (monic_prod_of_monic _ _ hSm), natDegree_X]
    omega
  have hN := not_isUnit_of_natDegree_pos (X * ∏ q ∈ S, q + 1)
    (by rwa [natDegree_add_eq_left_of_natDegree_lt (by simpa using hPdeg)])
  obtain ⟨q, hqm, hqirr, hqdvd⟩ := exists_monic_irreducible_factor _ hN
  have hqS : q ∈ S := Finset.mem_image.mpr ⟨⟨q, hqirr, hqm, dvd_zero q⟩, Finset.mem_univ _, rfl⟩
  have h1 : q ∣ X * ∏ q ∈ S, q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) X
  exact hqirr.not_isUnit (isUnit_of_dvd_one ((dvd_add_right h1).mp hqdvd))




/-- The monic linear factors of `f` correspond to the roots of `f`. -/
noncomputable def linearEquivRoots :
    {p : f.Factors // (p : K[X]).natDegree = 1} ≃ {x : K // f.eval x = 0} where
  toFun p := ⟨-((p : f.Factors) : K[X]).coeff 0,
    eval_eq_zero_of_dvd_of_eval_eq_zero (p : f.Factors).dvd <| by
      conv_lhs => rw [(p : f.Factors).monic.eq_X_add_C p.property]
      simp⟩
  invFun x := ⟨⟨X - C (x : K), irreducible_X_sub_C _, monic_X_sub_C _,
    dvd_iff_isRoot.mpr x.property⟩, natDegree_X_sub_C _⟩
  left_inv p := Subtype.ext <| Subtype.ext <| by
    simpa using ((p : f.Factors).monic.eq_X_add_C p.property).symm
  right_inv x := Subtype.ext <| by simp









end Factors

/-! ### Degrees of the normalized irreducible factors

`Polynomial.Factors` keeps `DecidableEq K` out of its statements by working with a subtype, at
the cost of forgetting multiplicities. The lemmas below are the counterparts for
`normalizedFactors`, which does record them.
-/

variable [DecidableEq K]


/-- For a nonzero squarefree polynomial over a field, the number of linear factors among its
normalized irreducible factors is the number of its distinct roots. Over a finite field this
bounds the number of linear factors by the number of elements of the field. -/
lemma count_one_map_natDegree_normalizedFactors {g : K[X]} (hsq : Squarefree g) :
    ((normalizedFactors g).map natDegree).count 1 = g.roots.toFinset.card := by
  have hg := hsq.ne_zero
  have := Factors.finite hg
  let _ : Fintype g.Factors := Fintype.ofFinite _
  -- Squarefreeness lists the normalized factors as the distinct factors `g.Factors`; the linear
  -- ones correspond to the roots through `Factors.linearEquivRoots`.
  have hlin : ((normalizedFactors g).map natDegree).count 1 =
      Nat.card {p : g.Factors // (p : K[X]).natDegree = 1} := by
    simp [Multiset.count_map, Factors.normalizedFactors_eq_map_univ_val hsq, eq_comm (a := 1),
      Fintype.card_subtype, Finset.card_def]
  rw [hlin, Nat.card_congr Factors.linearEquivRoots, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [hg])


section Roots

variable {L : Type*} [Field L] [Algebra K L] [DecidableEq L]




end Roots

end Polynomial

end
