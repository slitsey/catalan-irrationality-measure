module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Family
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhaseReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.NominalValue

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem exponential_reflection (m : ℝ) (v a b e : ℂ)
    (h : a - e = star (b - e))
    (he : star (v * Complex.exp ((m : ℂ) * e)) = v * Complex.exp ((m : ℂ) * e)) :
    v * Complex.exp ((m : ℂ) * a) = star (v * Complex.exp ((m : ℂ) * b)) := by
  have ha : a = e + star (b - e) := by linear_combination h
  have hs : Complex.exp ((m : ℂ) * star (b - e)) = star (Complex.exp ((m : ℂ) * (b - e))) := by
    have hm : (m : ℂ) * star (b - e) = star ((m : ℂ) * (b - e)) := by simp [star_mul']
    rw [hm]
    simpa only [Complex.star_def] using (Complex.exp_conj (x := (m : ℂ) * (b - e)))
  calc
    _ = (v * Complex.exp ((m : ℂ) * e)) * Complex.exp ((m : ℂ) * star (b - e)) := by
      rw [ha, mul_add, Complex.exp_add]; ring
    _ = star (v * Complex.exp ((m : ℂ) * e)) * star (Complex.exp ((m : ℂ) * (b - e))) := by rw [he, hs]
    _ = star ((v * Complex.exp ((m : ℂ) * e)) * Complex.exp ((m : ℂ) * (b - e))) := (star_mul' _ _).symm
    _ = _ := by congr 1; rw [mul_assoc, ← Complex.exp_add]; congr 1; ring

theorem CurveData.regularPhase_center {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    X.regularPhase (-1) = C.g 0 (-1) := by
  dsimp [regularPhase]
  rw [X.gauge_centers.1, X.gauge_centers.2.1]
  ring

theorem CurveData.spectator_center_imaginary {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    (X.S₁ (-1)).im = 0 ∧ (X.S₃ (-1)).im = -Real.pi := by
  have h1 : AnalyticAt ℂ X.S₁ ((-1 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using (X.analytic (-1) X.center).2.2.2.2.1
  have h3 : AnalyticAt ℂ X.S₃ ((-1 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using (X.analytic (-1) X.center).2.2.2.2.2
  constructor
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      (imaginary_center_of_trace h1 (X.gauge_imaginary_trace.mono fun _ hx => hx.2.1))
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      (imaginary_center_of_trace h3 (X.gauge_imaginary_trace.mono fun _ hx => hx.2.2))
theorem center_active_exponential {P : Parameters} (C : Curve P) (j : ℕ) :
    Complex.exp ((P.n0*j : ℝ) * C.g 0 (-1)) =
      (Real.exp ((P.n0*j : ℝ) * (C.g 0 (-1)).re) : ℂ) * gapPhase C j := by
  rw [Complex.ofReal_exp, gapPhase, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, phase_zero_im_center C] <;> ring

theorem exp_real_of_im_zero (m : ℝ) {a : ℂ} (ha : a.im = 0) :
    star (Complex.exp ((m : ℂ) * a)) = Complex.exp ((m : ℂ) * a) := by
  have he : a = (a.re : ℂ) := Complex.ext (by simp) (by simpa using ha)
  rw [he]
  simp [← Complex.ofReal_mul, ← Complex.ofReal_exp]

theorem exp_real_of_im_neg_pi (n : ℕ) {a : ℂ} (ha : a.im = -Real.pi) :
    star (Complex.exp ((n : ℂ) * a)) = Complex.exp ((n : ℂ) * a) := by
  have he : Complex.exp ((n : ℂ) * a) =
      (Real.exp ((n : ℝ) * a.re) : ℂ) * (-1 : ℂ) ^ n := by
    rw [← Seams.exp_neg_nat_pi n, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, ha] <;> ring
  rw [he, star_mul']
  simp only [star_pow, star_neg, star_one, Complex.star_def, Complex.conj_ofReal]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
