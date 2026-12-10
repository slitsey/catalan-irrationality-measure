module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set

theorem ratio_den_ne_zero (ξ η x : ℝ) {w : ℂ} (hw : 0 < w.im) :
    w + (Primitive.w ξ η x : ℂ)⁻¹ ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [← Complex.ofReal_inv, Complex.add_im, Complex.ofReal_im, add_zero,
    Complex.zero_im] at hi
  linarith

/-- Each logarithmic ratio maps the open upper half-plane into itself. -/
theorem ratio_im_pos (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) :
    0 < (ratio ξ η x w).im := by
  let a := Primitive.w ξ η x
  have ha : 0 < a := Primitive.w_positive ξ η x hη
  have hd : 0 < Complex.normSq (w + (a : ℂ)⁻¹) :=
    Complex.normSq_pos.mpr (ratio_den_ne_zero ξ η x hw)
  change 0 < ((w - (a : ℂ)) / (w + (a : ℂ)⁻¹)).im
  rw [Complex.div_im]
  simp only [← Complex.ofReal_inv, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero] at hd ⊢
  have hn : w.im * (w.re + a⁻¹) - (w.re - a) * w.im = w.im * (a + a⁻¹) := by ring
  rw [← sub_div, hn]
  exact div_pos (mul_pos hw (add_pos ha (inv_pos.mpr ha))) hd

theorem ratio_mem_slitPlane (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) :
    ratio ξ η x w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (ratio_im_pos ξ η x hη hw)))

theorem ratio_analyticAt (ξ η x : ℝ) {w : ℂ} (hw : 0 < w.im) :
    AnalyticAt ℂ (ratio ξ η x) w := by
  exact (analyticAt_id.sub analyticAt_const).div
    (analyticAt_id.add analyticAt_const) (ratio_den_ne_zero ξ η x hw)

theorem log_ratio_analyticAt (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : 0 < w.im) :
    AnalyticAt ℂ (fun v => Complex.log (ratio ξ η x v)) w :=
  (ratio_analyticAt ξ η x hw).clog (ratio_mem_slitPlane ξ η x hη hw)

/-- The tip fixes the branch of every principal logarithm simultaneously. -/
theorem ratio_I (ξ η x : ℝ) (hη : 0 < η) : ratio ξ η x I = I * (Primitive.w ξ η x : ℂ) := by
  let a := (Primitive.w ξ η x : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  have hd := ratio_den_ne_zero ξ η x (w := I) (by norm_num)
  change (I - a) / (I + a⁻¹) = I * a
  apply (div_eq_iff hd).mpr
  rw [mul_add, mul_assoc I a a⁻¹, mul_inv_cancel₀ ha, mul_one]
  have hi : I * a * I = -a := by
    calc
      I * a * I = (I * I) * a := by ring
      _ = -a := by simp [I_sq]
  rw [hi]
  ring
#print axioms ratio_im_pos
#print axioms log_ratio_analyticAt

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


