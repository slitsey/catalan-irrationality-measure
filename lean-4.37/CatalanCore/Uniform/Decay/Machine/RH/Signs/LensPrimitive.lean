module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Harmonic

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric Complex
open CatalanMeasure.Parametric

namespace Beta

/-- A local logarithm of the preimage ratio has differential dz/sq(z). -/
theorem hasDerivAt_log_ratio {z d : ℂ} (hz : 0 < z.im) (hd : d ≠ 0)
    (hsl : (z + sqUpper z) / d ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => Complex.log ((w + sqUpper w) / d)) (1 / sqUpper z) z := by
  have hm : z ≠ -1 := by intro h; simpa [h] using hz
  have hp : z ≠ 1 := by intro h; simpa [h] using hz
  have hs : sqUpper z ≠ 0 := sqUpper_ne_zero hm hp
  have hminus : -I * (z - 1) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hz
  have hplus : -I * (z + 1) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hz
  have hZ := (hasDerivAt_id z).add (hasDerivAt_sqUpper hminus hplus hs)
  have hh := (hZ.div_const d).clog hsl
  convert hh using 1
  · ext w
    rfl
  · simp only [Pi.add_apply, id_eq]
    field_simp [hd, hs, add_sqUpper_ne_zero z]
    ring

end Beta

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- A local complex primitive with real part equal to the lens phase. The ratio
inside the logarithm equals one at e, so its logarithm is analytic near e. -/
noncomputable def lensPrimitive (e : ℝ) (z : ℂ) : ℂ :=
  C.g 1 z - C.g 0 z + ((2 * (P.g0 / P.n0 : ℝ) : ℝ) : ℂ) *
    (Complex.log ((z + Beta.sqUpper z) / ((e : ℂ) + Beta.sqUpper e)) +
      (Real.log ‖(e : ℂ) + Beta.sqUpper e‖ : ℂ))

theorem re_lensPrimitive (e : ℝ) {z : ℂ} (hz : 0 ≤ z.im) :
    (C.lensPrimitive e z).re = C.lensPhase z := by
  have hnz := norm_ne_zero_iff.mpr (Beta.add_sqUpper_ne_zero z)
  have hne := norm_ne_zero_iff.mpr (Beta.add_sqUpper_ne_zero (e : ℂ))
  simp only [lensPrimitive, lensPhase, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.log_re, mul_zero, sub_zero,
    norm_div]
  rw [Real.log_div hnz hne, Beta.sqUpper_eq_sq hz]
  dsimp [Beta.z₂]
  ring

theorem hasDerivAt_lensPrimitive (e : ℝ) {z : ℂ} (hz : 0 < z.im)
    (hsl : (z + Beta.sqUpper z) / ((e : ℂ) + Beta.sqUpper e) ∈ slitPlane) :
    HasDerivAt (C.lensPrimitive e) (C.y 1 z - C.y 0 z) z := by
  have hlog := Beta.hasDerivAt_log_ratio hz (Beta.add_sqUpper_ne_zero (e : ℂ)) hsl
  have hh := ((C.g_deriv 1 z hz).sub (C.g_deriv 0 z hz)).add
    ((hlog.add_const (Real.log ‖(e : ℂ) + Beta.sqUpper e‖ : ℂ)).const_mul
      ((2 * (P.g0 / P.n0 : ℝ) : ℝ) : ℂ))
  convert hh using 1
  · rfl
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Beta.sqUpper_eq_sq (le_of_lt hz)]
    push_cast
    ring

/-- The normalized logarithm stays on its analytic branch near its centre. -/
theorem eventually_lensPrimitive_log_ratio (e : ℝ) :
    ∀ᶠ z in 𝓝 (e : ℂ),
      (z + Beta.sqUpper z) / ((e : ℂ) + Beta.sqUpper e) ∈ slitPlane := by
  have hratio : ContinuousAt (fun z : ℂ => (z + Beta.sqUpper z) /
      ((e : ℂ) + Beta.sqUpper e)) (e : ℂ) :=
    (continuousAt_id.add (Beta.continuousAt_sqUpper (by simp))).div_const _
  have hvalue : ((e : ℂ) + Beta.sqUpper e) / ((e : ℂ) + Beta.sqUpper e) ∈ slitPlane := by
    simp [Beta.add_sqUpper_ne_zero]
  exact hratio.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hvalue)

theorem continuousWithinAt_lensPrimitive (e : ℝ) {z : ℂ} (hz : 0 ≤ z.im)
    (hsl : (z + Beta.sqUpper z) / ((e : ℂ) + Beta.sqUpper e) ∈ slitPlane) :
    ContinuousWithinAt (C.lensPrimitive e) {w | 0 ≤ w.im} z := by
  have hrat : ContinuousAt (fun w : ℂ => (w + Beta.sqUpper w) /
      ((e : ℂ) + Beta.sqUpper e)) z :=
    (continuousAt_id.add (Beta.continuousAt_sqUpper hz)).div_const _
  have hlog := hrat.clog hsl
  exact ((C.g_cont 1 z hz).sub (C.g_cont 0 z hz)).add
    (continuousWithinAt_const.mul (hlog.continuousWithinAt.add continuousWithinAt_const))

/-- The chosen complex primitive is continuous in a closed upper half-disc at e. -/
theorem exists_continuousOn_lensPrimitive (e : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ContinuousOn (C.lensPrimitive e) (ball (e : ℂ) r ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_lensPrimitive_log_ratio e)
  exact ⟨r, hr, fun z hz => (C.continuousWithinAt_lensPrimitive e hz.2 (hb hz.1)).mono inter_subset_right⟩

end Curve
end CatalanCore.Uniform.Decay.Machine.RH

