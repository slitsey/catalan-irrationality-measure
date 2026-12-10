module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Defs
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalReality

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Complex

theorem real_derivative_of_real_trace {f : ℂ → ℂ} {a : ℝ} {v : ℂ}
    (hf : HasDerivAt f v (a : ℂ)) (hr : ∀ x : ℝ, (f x).im=0) : v.im=0 := by
  have hfi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hf.comp_ofReal
  have he : (fun x : ℝ => (f x).im)=fun _ => (0 : ℝ) := funext hr
  have hfi' : HasDerivAt (fun x : ℝ => (f x).im) v.im a := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using hfi
  rw [he] at hfi'
  exact hfi'.unique (hasDerivAt_const a 0)

theorem real_hessian_positive_of_bounds (x y z : ℂ)
    (hxi : x.im=0) (hyi : y.im=0) (hzi : z.im=0)
    (hx : -(44/100 : ℝ) ≤ x.re ∧ x.re ≤ -(43/100 : ℝ))
    (hy : -(31/100 : ℝ) ≤ y.re ∧ y.re ≤ -(29/100 : ℝ))
    (hz : -(54/100 : ℝ) ≤ z.re ∧ z.re ≤ -(52/100 : ℝ)) :
    x ≠ 0 ∧ 0 < (x*z-y^2).re := by
  constructor
  · intro he
    have hh := hx.2
    rw [he,Complex.zero_re] at hh
    norm_num at hh
  · simp only [Complex.sub_re,Complex.mul_re,pow_two,hxi,hyi,hzi,mul_zero,sub_zero]
    have hp := mul_nonneg (show 0 ≤ -x.re-43/100 by linarith)
      (show 0 ≤ -z.re-52/100 by linarith)
    have hq := mul_nonneg (show 0 ≤ y.re+31/100 by linarith)
      (show 0 ≤ 31/100-y.re by linarith)
    nlinarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem complex_hessian_nonzero_of_bounds (x y z : ℂ)
    (hxr : -(650/100 : ℝ) ≤ x.re ∧ x.re ≤ -(649/100 : ℝ))
    (hxi : (985/100 : ℝ) ≤ x.im ∧ x.im ≤ (986/100 : ℝ))
    (hyr : (659/100 : ℝ) ≤ y.re ∧ y.re ≤ (661/100 : ℝ))
    (hyi : (501/100 : ℝ) ≤ y.im ∧ y.im ≤ (503/100 : ℝ))
    (hzr : (312/100 : ℝ) ≤ z.re ∧ z.re ≤ (314/100 : ℝ))
    (hzi : -(424/100 : ℝ) ≤ z.im ∧ z.im ≤ -(422/100 : ℝ)) :
    x ≠ 0 ∧ x*z-y^2 ≠ 0 := by
  have hpos : 0 < (x*z-y^2).re := by
    simp only [Complex.sub_re,Complex.mul_re,pow_two]
    have hp := mul_nonneg (show 0 ≤ x.re+650/100 by linarith) (show 0 ≤ z.re by linarith)
    have hq := mul_nonneg (show 0 ≤ x.im-985/100 by linarith) (show 0 ≤ -z.im by linarith)
    have hr := mul_nonneg (show 0 ≤ 661/100-y.re by linarith) (show 0 ≤ 661/100+y.re by linarith)
    have hs := mul_nonneg (show 0 ≤ y.im-501/100 by linarith) (show 0 ≤ y.im+501/100 by linarith)
    nlinarith [hxr.1,hxr.2,hxi.1,hxi.2,hyr.1,hyr.2,hyi.1,hyi.2,hzr.1,hzr.2,hzi.1,hzi.2]
  constructor
  · intro he
    have hh := hxr.2
    rw [he,Complex.zero_re] at hh
    norm_num at hh
  · intro he
    rw [he,Complex.zero_re] at hpos
    exact lt_irrefl _ hpos

#print axioms real_hessian_positive_of_bounds
#print axioms complex_hessian_nonzero_of_bounds

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
