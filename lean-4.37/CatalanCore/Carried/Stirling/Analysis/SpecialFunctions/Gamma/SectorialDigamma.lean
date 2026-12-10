/-
Copyright (c) 2026 The Tau Ceti contributors and Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex, Robby Sneiderman
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import CatalanCore.Carried.Stirling.Analysis.Calculus.Deriv.Fract
public import CatalanCore.Carried.Stirling.Analysis.Complex.Sector.Bounds
public import CatalanCore.Carried.Stirling.Analysis.Complex.SlitPlane
public import CatalanCore.Carried.Stirling.Analysis.SpecialFunctions.Gamma.GaussSeries
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.RingTheory.Polynomial.Pochhammer
import CatalanCore.Carried.Stirling.Analysis.SpecialFunctions.Integrals.PeriodicStieltjes

public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral Asymptotics

namespace Complex

private theorem add_natCast_ne_zero {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) : s + N ≠ 0 := by
  simpa only [ofReal_natCast] using mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ (Nat.cast_nonneg N)

private theorem nonpole_of_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) :
    ∀ n : ℕ, s ≠ -(n : ℂ) := by
  intro n hn
  rcases mem_slitPlane_iff.mp hs with h | h
  · rw [hn, neg_re, natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact h (by simp [hn])

private theorem hasDerivAt_inv_add_ofReal {s : ℂ} {t : ℝ} (hs : s + t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (s + (u : ℂ))⁻¹) (-1 / (s + t) ^ 2) t := by
  simpa using (((hasDerivAt_id (t : ℂ)).const_add s).inv hs).comp_ofReal

private theorem hasDerivAt_log_add_ofReal {s : ℂ} {t : ℝ} (hs : s + t ∈ slitPlane) :
    HasDerivAt (fun u : ℝ ↦ Complex.log (s + (u : ℂ))) ((s + t)⁻¹) t := by
  simpa using ((Complex.hasDerivAt_log hs).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).const_add s)).comp_ofReal

private theorem continuousOn_inv_add_ofReal_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ((s + (t : ℂ)) ^ 2)⁻¹) (Icc 0 (N : ℝ)) :=
  ((continuousOn_const.add continuous_ofReal.continuousOn).pow 2).inv₀
    fun _ ht ↦ pow_ne_zero _ (mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ ht.1)

private theorem continuousOn_add_one_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ((t : ℂ) + 1) / (s + t) ^ 2) (Icc 0 (N : ℝ)) :=
  (continuous_ofReal.continuousOn.add continuousOn_const).div
    ((continuousOn_const.add continuous_ofReal.continuousOn).pow 2)
    fun _ ht ↦ pow_ne_zero _ (mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ ht.1)

private theorem intervalIntegrable_fract_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) volume 0 N := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg N)]
  simp only [div_eq_mul_inv]
  apply (continuousOn_inv_add_ofReal_sq hs N).integrableOn_Icc.bdd_mul
  · exact (continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable
  · exact Eventually.of_forall fun t ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)] using
        (Int.fract_lt_one t).le

private theorem integral_add_one_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t : ℝ in 0..(N : ℝ), ((t : ℂ) + 1) / (s + t) ^ 2 =
      Complex.log (s + N) + (s - 1) / (s + N) - (Complex.log s + (s - 1) / s) := by
  have hderiv (t : ℝ) (ht : t ∈ uIcc 0 (N : ℝ)) :
      HasDerivAt (fun u : ℝ ↦ Complex.log (s + (u : ℂ)) + (s - 1) / (s + u))
        (((t : ℂ) + 1) / (s + t) ^ 2) t := by
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    have h := (hasDerivAt_log_add_ofReal (TauCeti.add_ofReal_mem_slitPlane hs ht.1)).add
      ((hasDerivAt_inv_add_ofReal (mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ ht.1)).const_mul
        (s - 1))
    convert h using 1
    · ext u
      simp only [div_eq_mul_inv, Pi.add_apply]
    · field_simp
      ring
  simpa only [Complex.ofReal_zero, add_zero, Complex.ofReal_natCast] using
    integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_add_one_div_add_sq hs N).intervalIntegrable_of_Icc (Nat.cast_nonneg N))

/-- Abel summation with unit weights for `(s + k)⁻¹`, with the derivative of `(s + t)⁻¹` in the
remainder. -/
private theorem sum_inv_add_eq_sub_integral_floor {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ = (s + N)⁻¹ * ((N : ℂ) + 1) -
      ∫ t in Ioc (0 : ℝ) N, -1 / (s + t) ^ 2 * ((⌊t⌋₊ : ℂ) + 1) := by
  let f : ℝ → ℂ := fun t ↦ (s + (t : ℂ))⁻¹
  have hd (t : ℝ) (ht : t ∈ Icc 0 (N : ℝ)) : HasDerivAt f (-1 / (s + t) ^ 2) t :=
    hasDerivAt_inv_add_ofReal (mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ ht.1)
  have hc : ContinuousOn (fun t : ℝ ↦ -1 / (s + t) ^ 2) (Icc 0 (N : ℝ)) := by
    simpa only [div_eq_mul_inv] using (continuousOn_inv_add_ofReal_sq hs N).const_mul (-1)
  have hA := sum_mul_eq_sub_integral_mul' (fun _ : ℕ ↦ (1 : ℂ)) N
    (fun t ht ↦ (hd t ht).differentiableAt)
    (hc.integrableOn_Icc.congr_fun (fun t ht ↦ (hd t ht).deriv.symm) measurableSet_Icc)
  have hsum (m : ℕ) : ∑ _ ∈ Finset.Icc 0 m, (1 : ℂ) = (m : ℂ) + 1 := by simp
  simp only [hsum, mul_one] at hA
  rw [setIntegral_congr_fun measurableSet_Ioc
    (fun t ht ↦ by rw [(hd t (Ioc_subset_Icc_self ht)).deriv])] at hA
  dsimp [f] at hA
  rw [hA]

/-- Splitting `⌊t⌋₊ + 1 = (t + 1) - fract t` separates the Abel remainder into a smooth kernel
and the fractional-part kernel. -/
private theorem integral_floor_eq_neg_add_integral_fract {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t in Ioc (0 : ℝ) N, -1 / (s + t) ^ 2 * ((⌊t⌋₊ : ℂ) + 1) =
      -(∫ t : ℝ in 0..(N : ℝ), ((t : ℂ) + 1) / (s + t) ^ 2) +
        ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 := by
  rw [← integral_of_le (Nat.cast_nonneg N), ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add]
  · refine integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    have hfloor : (⌊t⌋₊ : ℂ) + ((Int.fract t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add]
      congr 1
      rw [natCast_floor_eq_intCast_floor ht.1, Int.floor_add_fract]
    linear_combination -((s + (t : ℂ)) ^ 2)⁻¹ * hfloor
  · exact ((continuousOn_add_one_div_add_sq hs N).intervalIntegrable_of_Icc
      (Nat.cast_nonneg N)).neg
  · exact intervalIntegrable_fract_div_add_sq hs N

/-- Abel summation for the reciprocal progression, with its exact fractional-part remainder.
The sum includes both endpoints; the integral ends at `N`. -/
theorem sum_inv_add_eq_log_sub_integral_fract {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹ = Complex.log (s + N) - Complex.log s + s⁻¹ -
      ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 := by
  rw [sum_inv_add_eq_sub_integral_floor hs N, integral_floor_eq_neg_add_integral_fract hs N,
    integral_add_one_div_add_sq hs N]
  have hrat : (s + N)⁻¹ * (N + 1) + (s - 1) / (s + N) - (s - 1) / s = s⁻¹ := by
    field_simp [slitPlane_ne_zero hs, add_natCast_ne_zero hs N]
    ring
  linear_combination hrat





private theorem integral_inv_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t : ℝ in 0..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ = s⁻¹ - (s + N)⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 (N : ℝ)) :
      HasDerivAt (fun u : ℝ ↦ -(s + (u : ℂ))⁻¹) (((s + (t : ℂ)) ^ 2)⁻¹) t := by
    rw [uIcc_of_le (Nat.cast_nonneg N)] at ht
    convert (hasDerivAt_inv_add_ofReal (mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ ht.1)).neg
      using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_inv_add_ofReal_sq hs N).intervalIntegrable_of_Icc (Nat.cast_nonneg N))]
  simp only [ofReal_natCast, ofReal_zero, add_zero]
  ring

/-- Integration by parts against `P₂`: the boundary terms vanish at the integers `0` and `N`. -/
private theorem integral_fract_sub_half_div_add_sq {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2 =
      2 * ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3 := by
  let u : ℝ → ℂ := fun t ↦ (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t ↦ ((s + (t : ℂ)) ^ 2)⁻¹
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hvd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt v (-2 / (s + t) ^ 3) t := by
    have hne := mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ ht
    have h := (((hasDerivAt_id (t : ℂ)).const_add s).pow 2).inv (pow_ne_zero 2 hne)
    refine HasDerivAt.congr_deriv (f := v) h.comp_ofReal ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  have hcont3 : ContinuousOn (fun t : ℝ ↦ -2 / (s + (t : ℂ)) ^ 3) (Icc 0 (N : ℝ)) :=
    continuousOn_const.div ((continuousOn_const.add continuous_ofReal.continuousOn).pow 3)
      fun _ ht ↦ pow_ne_zero _ (mem_slitPlane_iff_add_ofReal_ne_zero.mp hs _ ht.1)
  have hu'int : IntervalIntegrable (fun t : ℝ ↦ ((Int.fract t - 1 / 2 : ℝ) : ℂ)) volume 0 N := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hN).2 ?_
    refine Measure.integrableOn_of_bounded (μ := volume) (M := 1) measure_Icc_lt_top.ne
      ((continuous_ofReal.measurable.comp
        (measurable_fract.sub measurable_const)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]
  have hibp := integral_deriv_mul_eq_sub_of_hasDeriv_right (u := u) (v := v)
    (u' := fun t ↦ ((Int.fract t - 1 / 2 : ℝ) : ℂ)) (v' := fun t ↦ -2 / (s + t) ^ 3)
    (continuous_ofReal.comp (Int.continuous_fract_sq_sub_fract.div_const 2)).continuousOn
    (fun t ht ↦ by
      rw [uIcc_of_le hN] at ht
      exact (hvd t ht.1).continuousAt.continuousWithinAt)
    (fun t _ ↦ ((Int.hasDerivWithinAt_fract_sq_sub_fract t).div_const 2).ofReal_comp.congr_deriv
      (by push_cast; ring))
    (fun t ht ↦ by
      rw [min_eq_left hN] at ht
      exact (hvd t ht.1.le).hasDerivWithinAt)
    hu'int (hcont3.intervalIntegrable_of_Icc hN)
  have hu0 : u 0 = 0 := by simp [u]
  have huN : u N = 0 := by simp [u]
  rw [hu0, huN, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add] at hibp
  · have hrw : ∫ t : ℝ in 0..(N : ℝ), u t * (-2 / (s + t) ^ 3) =
        -2 * ∫ t : ℝ in 0..(N : ℝ), u t / (s + t) ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ ↦ ?_
      ring
    rw [hrw] at hibp
    have hl : ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2 =
        ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) * v t := by
      refine integral_congr fun t _ ↦ ?_
      simp only [v, div_eq_mul_inv]
    rw [hl]
    linear_combination hibp
  · exact hu'int.mul_continuousOn (fun t ht ↦ by
      rw [uIcc_of_le hN] at ht
      exact (hvd t ht.1).continuousAt.continuousWithinAt)
  · exact (hcont3.intervalIntegrable_of_Icc hN).continuousOn_mul
      (continuous_ofReal.comp (Int.continuous_fract_sq_sub_fract.div_const 2)).continuousOn

/-- The fractional-part remainder minus its mean `1 / (2s)` is the `P₂` remainder up to the
boundary term `-1 / (2 (s + N))`. -/
private theorem integral_fract_div_add_sq_sub_inv_two_mul {s : ℂ} (hs : s ∈ slitPlane) (N : ℕ) :
    (∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2) - (2 * s)⁻¹ =
      -(2 * (s + N))⁻¹ + 2 * ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3 := by
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hsplit : ∫ t : ℝ in 0..(N : ℝ), ((Int.fract t : ℝ) : ℂ) / (s + t) ^ 2 =
      (∫ t : ℝ in 0..(N : ℝ), ((Int.fract t - 1 / 2 : ℝ) : ℂ) / (s + t) ^ 2) +
        (1 / 2 : ℂ) * ∫ t : ℝ in 0..(N : ℝ), ((s + (t : ℂ)) ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · refine integral_congr fun t _ ↦ ?_
      push_cast
      ring
    · have h := intervalIntegrable_fract_div_add_sq hs N
      have h2 := ((continuousOn_inv_add_ofReal_sq hs N).intervalIntegrable_of_Icc (μ := volume)
        hN).const_mul (1 / 2 : ℂ)
      refine (h.sub h2).congr fun t _ ↦ ?_
      push_cast
      ring
    · exact ((continuousOn_inv_add_ofReal_sq hs N).intervalIntegrable_of_Icc (μ := volume)
        hN).const_mul _
  rw [hsplit, integral_fract_sub_half_div_add_sq hs N, integral_inv_add_sq hs N]
  field_simp [slitPlane_ne_zero hs, add_natCast_ne_zero hs N]
  ring

/-- Exact `P₂` Stieltjes integral representation of `ψ(s) - log s + 1 / (2s)` for
`s ∈ slitPlane ∪ {0}`:
`digamma s - log s + (2 * s)⁻¹ = -2 * ∫_{t > 0} ((fract t - fract t ^ 2) / 2) / (s + t) ^ 3 dt`
(at `s = 0` the integrand is not integrable and both sides vanish). -/
theorem digamma_sub_log_add_inv_two_mul_eq_integral {s : ℂ} (hs : s ∈ slitPlane ∪ {0}) :
    digamma s - Complex.log s + (2 * s)⁻¹ =
      -2 * ∫ t : ℝ in Ioi 0, (((Int.fract t - Int.fract t ^ 2) / 2 : ℝ) : ℂ) / (s + t) ^ 3 := by
  rcases hs with hs | rfl
  · obtain ⟨c, hc, hden⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hs
    have hlim1 := (((tendsto_log_add_sub_sum_inv_add (nonpole_of_mem_slitPlane hs)).sub_const
      (Complex.log s)).add_const (2 * s)⁻¹)
    have hinv : Tendsto (fun N : ℕ ↦ -(2 * (s + (N : ℂ)))⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ ↦ (2 * (c * (1 + (N : ℝ))))⁻¹)
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · have hN := hden N (Nat.cast_nonneg N)
        rw [ofReal_natCast, add_comm (N : ℂ) s] at hN
        rw [norm_neg, norm_inv, norm_mul, Complex.norm_two]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hN zero_le_two)
      · refine tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop zero_lt_two ?_)
        exact Tendsto.const_mul_atTop hc
          (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have hlim2 : Tendsto (fun N : ℕ ↦ -(2 * (s + (N : ℂ)))⁻¹ + (-2) *
        ∫ t : ℝ in 0..(N : ℝ), (((Int.fract t - Int.fract t ^ 2) / 2 : ℝ) : ℂ) / (s + t) ^ 3)
        atTop (𝓝 (-2 * ∫ t : ℝ in Ioi 0,
          (((Int.fract t - Int.fract t ^ 2) / 2 : ℝ) : ℂ) / (s + t) ^ 3)) := by
      simpa using hinv.add ((intervalIntegral_tendsto_integral_Ioi 0
        ((TauCeti.integrableOn_Ioi_fract_sub_fract_sq_div_add_pow_iff (j := 1)).mpr hs)
        tendsto_natCast_atTop_atTop).const_mul (-2))
    refine tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ ?_)
    rw [sum_inv_add_eq_log_sub_integral_fract hs N]
    have hker := integral_fract_div_add_sq_sub_inv_two_mul hs N
    have hneg : ∫ t : ℝ in 0..(N : ℝ),
        (((Int.fract t ^ 2 - Int.fract t) / 2 : ℝ) : ℂ) / (s + t) ^ 3 =
        -(∫ t : ℝ in 0..(N : ℝ),
          (((Int.fract t - Int.fract t ^ 2) / 2 : ℝ) : ℂ) / (s + t) ^ 3) := by
      rw [← intervalIntegral.integral_neg]
      refine integral_congr fun t _ ↦ ?_
      push_cast
      ring
    rw [hneg] at hker
    linear_combination -hker
  · have hlhs : digamma 0 - Complex.log 0 + (2 * (0 : ℂ))⁻¹ = 0 := by
      simp [digamma_def, logDeriv_apply]
    rw [hlhs, integral_undef
      (mt (TauCeti.integrableOn_Ioi_fract_sub_fract_sq_div_add_pow_iff (z := 0) (j := 1)).mp
        (by simp)), mul_zero]




end Complex
