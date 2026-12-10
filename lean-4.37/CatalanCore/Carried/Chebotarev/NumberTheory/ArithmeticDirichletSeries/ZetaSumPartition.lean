/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.Algebra.Order.Group.Indicator
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Convergence

set_option autoImplicit true

public section

namespace NumberField.Set

open IsDedekindDomain (HeightOneSpectrum)
open scoped symmDiff

-- `primeIdealZetaSum` lives in `NumberField.Set`, so dot notation on a set of primes finds it
-- only while `NumberField` is open.
open NumberField

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}


/-- **The sum is subadditive along a union.** The sum over `S ∪ T` is at most the sum over `S`
plus the sum over `T`.

No summability is needed: if the series over `S ∪ T` diverges, its sum is read as `0`. -/
theorem primeIdealZetaSum_union_le (S T : Set (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    (S ∪ T).primeIdealZetaSum s ≤ S.primeIdealZetaSum s + T.primeIdealZetaSum s := by
  set f := fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)
  have hf : ∀ (A : Set (HeightOneSpectrum (𝓞 K))) 𝔭, 0 ≤ A.indicator f 𝔭 :=
    fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def, tsum_subtype (S ∪ T) f,
    tsum_subtype S f, tsum_subtype T f]
  by_cases h : Summable ((S ∪ T).indicator f)
  · have hS := h.of_nonneg_of_le (hf S)
      (Set.indicator_le_indicator_of_subset Set.subset_union_left fun _ ↦ by positivity)
    have hT := h.of_nonneg_of_le (hf T)
      (Set.indicator_le_indicator_of_subset Set.subset_union_right fun _ ↦ by positivity)
    rw [← hS.tsum_add hT]
    -- Pointwise, the indicators of `S ∪ T` and `S ∩ T` add up to those of `S` and `T`.
    refine h.tsum_le_tsum (fun 𝔭 ↦ ?_) (hS.add hT)
    rw [← Set.indicator_union_add_inter_apply f S T 𝔭]
    exact le_add_of_nonneg_right (hf _ 𝔭)
  · rw [tsum_eq_zero_of_not_summable h]
    exact add_nonneg (tsum_nonneg (hf S)) (tsum_nonneg (hf T))

/-- **Changing a set by a small symmetric difference changes the sum by little.** Given
summability over `T`, the sum over `S` is at most the sum over `T` plus the sum over `S ∆ T`.

No summability over `S ∆ T` is needed: if that series diverges, then so does the one over `S`. -/
theorem primeIdealZetaSum_le_add_symmDiff {S T : Set (HeightOneSpectrum (𝓞 K))} {s : ℝ}
    (hT : Summable fun 𝔭 : T ↦ (Ideal.absNorm 𝔭.val.asIdeal : ℝ) ^ (-s)) :
    S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s + (S ∆ T).primeIdealZetaSum s := by
  by_cases hS : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.val.asIdeal : ℝ) ^ (-s)
  · -- `S` lies in `S ∪ T = T ∪ S ∆ T`, which is summable because `S` and `T \ S` are.
    have hST : Summable fun 𝔭 : ↥(S ∪ T) ↦ (Ideal.absNorm 𝔭.val.asIdeal : ℝ) ^ (-s) := by
      have hdiff : Summable fun 𝔭 : ↥(T \ S) ↦ (Ideal.absNorm 𝔭.val.asIdeal : ℝ) ^ (-s) := by
        simpa only [Function.comp_def, Set.coe_inclusion] using
          hT.comp_injective (Set.inclusion_injective Set.sdiff_subset)
      have := hS.hasSum.add_disjoint (f := fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)) Set.disjoint_sdiff_right hdiff.hasSum
      rw [Set.union_sdiff_self] at this
      exact this.summable
    calc S.primeIdealZetaSum s ≤ (S ∪ T).primeIdealZetaSum s :=
          primeIdealZetaSum_mono_set Set.subset_union_left hST
      _ = (T ∪ S ∆ T).primeIdealZetaSum s :=
          congrArg (primeIdealZetaSum · s) (right_sup_symmDiff S T).symm
      _ ≤ _ := primeIdealZetaSum_union_le T (S ∆ T) s
  · rw [primeIdealZetaSum_def S, tsum_eq_zero_of_not_summable hS]
    exact add_nonneg (primeIdealZetaSum_nonneg T s) (primeIdealZetaSum_nonneg _ s)



end NumberField.Set
