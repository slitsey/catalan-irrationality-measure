/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.DirichletDensityBounds
import all Mathlib.NumberTheory.NumberField.DirichletDensity
import CatalanCore.Carried.Chebotarev.Analysis.SpecialFunctions.Log.OneDivSub
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Convergence
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
import CatalanCore.Carried.Chebotarev.Topology.Algebra.Order.Field

set_option autoImplicit true

public section

open Filter Asymptotics IsDedekindDomain NumberField
open scoped Topology

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **The prime sum is at most `log ζ_K(s)`.** For real `s > 1`, the sum of `N(𝔭) ^ (-s)` over all
height-one primes is at most the real logarithm of `ζ_K(s)`. -/
theorem primeIdealZetaSum_univ_le_log_dedekindZeta_re {s : ℝ} (hs : 1 < s) :
    (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s ≤
      Real.log (dedekindZeta K s).re := by
  rw [log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs, Set.primeIdealZetaSum_univ]
  exact (summable_absNorm_rpow_primes_of_one_lt hs).tsum_le_tsum
    (fun P ↦ by
      have hpos : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
        linarith [P.absNorm_rpow_neg_le_half hs.le]
      linarith [Real.log_le_sub_one_of_pos hpos])
    (summable_neg_log_one_sub_absNorm_rpow hs)

/-- **`log ζ_K(s)` exceeds the prime sum by at most `2 [K : ℚ]`.** For real `s > 1`, the real
logarithm of `ζ_K(s)` is at most the all-prime sum at `s` plus `2 [K : ℚ]`, a constant independent
of `s` that bounds the contribution of the higher prime powers. -/
theorem log_dedekindZeta_re_le_primeIdealZetaSum_univ_add {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K s).re ≤
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s +
        2 * Module.finrank ℚ K := by
  rw [log_dedekindZeta_re_eq_tsum_neg_log_one_sub hs]
  have h := (abs_le.mp
    (abs_tsum_neg_log_one_sub_sub_primeIdealZetaSum_le (K := K) hs)).2
  linarith

/-! ### The residue and the logarithmic normalization -/

/-- **`log ζ_K(s) = log (1 / (s - 1)) + log κ_K + o(1)`.** As `s → 1⁺`, the difference between the
real logarithm of `ζ_K(s)` and `log (1 / (s - 1))` tends to the logarithm of the residue
`NumberField.dedekindZeta_residue K`. This is the logarithm of Mathlib's class number formula
`NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT`. -/
theorem tendsto_log_dedekindZeta_re_sub_log_one_div_sub_one :
    Tendsto (fun s : ℝ ↦ Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) := by
  have hre : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    refine (Complex.ofReal_re (dedekindZeta_residue K) ▸ h).congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
  refine (hre.log (dedekindZeta_residue_ne_zero K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s - 1 := sub_pos.mpr hs
  rw [Real.log_mul hs'.ne' (dedekindZeta_re_pos hs).ne', one_div, Real.log_inv]
  ring

/-- The all-prime sum stays within a bounded distance of `log (1 / (s - 1))` near `1⁺`. -/
private theorem exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      |(Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s -
        Real.log (1 / (s - 1))| ≤ C := by
  refine ⟨|Real.log (dedekindZeta_residue K)| + 1 +
    2 * Module.finrank ℚ K, ?_⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))| ≤
        |Real.log (dedekindZeta_residue K)| + 1 := by
    refine (tendsto_log_dedekindZeta_re_sub_log_one_div_sub_one (K := K)).abs.eventually
      (ge_mem_nhds ?_)
    linarith
  filter_upwards [hnear, self_mem_nhdsWithin] with s hnear hs
  have h1 := primeIdealZetaSum_univ_le_log_dedekindZeta_re (K := K) hs
  have h2 := log_dedekindZeta_re_le_primeIdealZetaSum_univ_add (K := K) hs
  have h3 : (0 : ℝ) ≤ 2 * Module.finrank ℚ K := by positivity
  rw [abs_le] at hnear ⊢
  constructor <;> linarith [hnear.1, hnear.2]


/-- **The all-prime sum diverges at `1`.** The sum of `N(𝔭) ^ (-s)` over all height-one primes of
`𝓞 K` tends to `+∞` as `s → 1⁺`. -/
theorem tendsto_primeIdealZetaSum_univ_atTop :
    Tendsto (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s)
      (𝓝[>] 1) atTop := by
  obtain ⟨C, hC⟩ := exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le (K := K)
  refine tendsto_atTop_mono' _ (hC.mono fun s hs ↦ ?_)
    (tendsto_atTop_add_const_right _ (-C) (Real.tendsto_log_one_div_sub_atTop 1))
  linarith [(abs_le.mp hs).1]

/-- **The all-prime sum is asymptotic to `log (1 / (s - 1))`.** The ratio of the sum of
`N(𝔭) ^ (-s)` over all height-one primes of `𝓞 K` to `log (1 / (s - 1))` tends to `1` as
`s → 1⁺`. -/
theorem tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one :
    Tendsto (fun s : ℝ ↦ (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s /
      Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_abs_primeIdealZetaSum_univ_sub_log_one_div_sub_one_le (K := K)
  exact tendsto_div_nhds_one_of_le_add_const_of_sub_const_le
    (Real.tendsto_log_one_div_sub_atTop 1)
    ⟨C, hC.mono fun s hs ↦ by linarith [(abs_le.mp hs).2]⟩
    ⟨C, hC.mono fun s hs ↦ by linarith [(abs_le.mp hs).1]⟩

end TauCeti

namespace NumberField.Set

open TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- **Dirichlet density in logarithmic normalization.** A set `S` of height-one primes of `𝓞 K`
has Dirichlet density `δ`, defined as the limit of `P_S(s) / P(s)` with `P` the all-prime sum,
exactly when `P_S(s) / log (1 / (s - 1))` tends to `δ` as `s → 1⁺`. -/
theorem hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    S.HasDirichletDensity δ ↔
      Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 δ) := by
  have hratio := tendsto_primeIdealZetaSum_univ_div_log_one_div_sub_one (K := K)
  have hP : ∀ᶠ s in 𝓝[>] (1 : ℝ),
      0 < (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s :=
    tendsto_primeIdealZetaSum_univ_atTop.eventually_gt_atTop 0
  have hL : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < Real.log (1 / (s - 1)) :=
    (Real.tendsto_log_one_div_sub_atTop 1).eventually_gt_atTop 0
  rw [HasDirichletDensity]
  constructor
  · intro h
    refine (mul_one δ ▸ h.mul hratio).congr' ?_
    filter_upwards [hP] with s hs
    rw [div_mul_div_cancel₀ hs.ne']
  · intro h
    refine (div_one δ ▸ h.div hratio one_ne_zero).congr' ?_
    filter_upwards [hL] with s hs
    rw [Pi.div_apply, div_div_div_cancel_right₀ hs.ne']





end NumberField.Set
