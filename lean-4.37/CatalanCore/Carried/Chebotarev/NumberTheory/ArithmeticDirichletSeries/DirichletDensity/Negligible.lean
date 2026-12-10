/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum

set_option autoImplicit true

public section

namespace NumberField.Set

open Filter IsDedekindDomain NumberField TauCeti
open scoped NumberField symmDiff Topology

variable {K : Type*} [Field K] [NumberField K]
variable {S T : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}

/-- **A bounded partial sum gives density zero.** If `P_S(s) ≤ C` for all `s` close enough to `1`
from the right, then `S` has Dirichlet density zero, because the all-prime denominator tends to
infinity. -/
theorem hasDirichletDensity_zero_of_eventually_le {C : ℝ}
    (h : ∀ᶠ s in 𝓝[>] (1 : ℝ), S.primeIdealZetaSum s ≤ C) : S.HasDirichletDensity 0 := by
  have hP := tendsto_primeIdealZetaSum_univ_atTop (K := K)
  refine hasDirichletDensity_iff.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_const_nhds (x := C)).div_atTop hP) ?_ ?_
  · filter_upwards with s
    exact div_nonneg (S.primeIdealZetaSum_nonneg s) (Set.univ.primeIdealZetaSum_nonneg s)
  · filter_upwards [h, hP.eventually_gt_atTop 0] with s hs hpos
    exact div_le_div_of_nonneg_right hs hpos.le

/-- **A convergent reciprocal-norm series gives density zero.** If `∑_{𝔭 ∈ S} N(𝔭)⁻¹` converges,
then `S` has Dirichlet density zero: for `s ≥ 1` every term `N(𝔭) ^ (-s)` is at most `N(𝔭)⁻¹`,
so the partial sums stay bounded as `s → 1⁺`. -/
theorem hasDirichletDensity_zero_of_summable
    (h : Summable fun 𝔭 : S ↦ (Ideal.absNorm 𝔭.val.asIdeal : ℝ) ^ (-1 : ℝ)) :
    S.HasDirichletDensity 0 := by
  refine hasDirichletDensity_zero_of_eventually_le (C := S.primeIdealZetaSum 1) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hle : ∀ 𝔭 : S, (Ideal.absNorm 𝔭.val.asIdeal : ℝ) ^ (-s) ≤
      (Ideal.absNorm 𝔭.val.asIdeal : ℝ) ^ (-1 : ℝ) := fun 𝔭 ↦
    Real.rpow_le_rpow_of_exponent_le (one_le_absNorm_real_of_nonZeroDivisors
      ⟨𝔭.val.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.val.ne_bot⟩) (by linarith)
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  exact (h.of_nonneg_of_le (fun _ ↦ by positivity) hle).tsum_le_tsum hle h

/-- **Finite sets of primes have Dirichlet density zero.** -/
theorem hasDirichletDensity_of_finite (hS : S.Finite) : S.HasDirichletDensity 0 := by
  refine hasDirichletDensity_zero_of_eventually_le (C := S.ncard) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  exact primeIdealZetaSum_le_card_of_finite hS (by linarith)


/-- **Subsets of sets of density zero have density zero.** -/
theorem HasDirichletDensity.zero_of_subset (hT : T.HasDirichletDensity 0) (hST : S ⊆ T) :
    S.HasDirichletDensity 0 :=
  hasDirichletDensity_of_subset_of_subset (Set.empty_subset S) hST hasDirichletDensity_empty hT

/-- **Sets of density zero are negligible.** If `T` has Dirichlet density `δ` and the symmetric
difference `S ∆ T` has Dirichlet density zero, then `S` has Dirichlet density `δ`. -/
theorem HasDirichletDensity.of_symmDiff (hT : T.HasDirichletDensity δ)
    (h : (S ∆ T).HasDirichletDensity 0) : S.HasDirichletDensity δ := by
  have hT' := hasDirichletDensity_iff.1 hT
  have h' := hasDirichletDensity_iff.1 h
  have hlo : Tendsto (fun s ↦ (T.primeIdealZetaSum s - (S ∆ T).primeIdealZetaSum s) /
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) (𝓝 δ) := by
    simpa only [sub_div, sub_zero] using hT'.sub h'
  have hhi : Tendsto (fun s ↦ (T.primeIdealZetaSum s + (S ∆ T).primeIdealZetaSum s) /
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s) (𝓝[>] 1) (𝓝 δ) := by
    simpa only [add_div, add_zero] using hT'.add h'
  refine hasDirichletDensity_iff.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    -- `P_T ≤ P_S + P_{S ∆ T}`, since `T ∆ S = S ∆ T`.
    have := primeIdealZetaSum_le_add_symmDiff (S := T) (T := S)
      (summable_absNorm_rpow_subtype_of_one_lt S hs)
    rw [symmDiff_comm] at this
    exact div_le_div_of_nonneg_right (by linarith) (Set.univ.primeIdealZetaSum_nonneg s)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    exact div_le_div_of_nonneg_right (primeIdealZetaSum_le_add_symmDiff
      (summable_absNorm_rpow_subtype_of_one_lt T hs)) (Set.univ.primeIdealZetaSum_nonneg s)

/-- Two sets of primes whose symmetric difference has Dirichlet density zero have the same
Dirichlet densities. -/
theorem hasDirichletDensity_iff_of_symmDiff (h : (S ∆ T).HasDirichletDensity 0) :
    S.HasDirichletDensity δ ↔ T.HasDirichletDensity δ :=
  ⟨fun hS ↦ hS.of_symmDiff (symmDiff_comm S T ▸ h), fun hT ↦ hT.of_symmDiff h⟩












end NumberField.Set

open IsDedekindDomain NumberField NumberField.Set

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **The primes of residue degree greater than one have Dirichlet density zero**, because their
reciprocal-norm series converges. -/
theorem hasDirichletDensity_higherDegreePrimes : (higherDegreePrimes K).HasDirichletDensity 0 :=
  hasDirichletDensity_zero_of_summable (summable_absNorm_rpow_higherDegreePrimes (by norm_num))



end TauCeti
