module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.PhaseDifferential
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Filter Topology Polynomial CoverAux

noncomputable def reducedCharacteristic (d : Data) : Polynomial ℝ := d.Q*branches d.roots
noncomputable def reducedCritical (d : Data) : Polynomial ℝ :=
  C d.A*(d.N*(2*d.H.derivative*reducedCharacteristic d+d.H*(reducedCharacteristic d).derivative)-
    2*d.N.derivative*d.H*reducedCharacteristic d)
noncomputable def reducedY (d : Data) (w : ℂ) : ℂ :=
  (Real.sqrt d.A : ℂ)*tipRoot d.η w*d.realRoots w

 theorem cancel_H_polynomial (d : Data) (h : d.Admissible) :
    d.H*reducedCritical d=2*d.E*d.N.derivative-d.N*d.E.derivative := by
  have he : d.E=d.N^2-C d.A*d.H^2*reducedCharacteristic d := by
    unfold reducedCharacteristic
    linear_combination -h.characteristic
  have hd := congrArg Polynomial.derivative he
  rw [he]
  simp only [derivative_sub,derivative_mul,derivative_pow,derivative_C,derivative_ofNat,
    reducedCritical]
  norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one,zero_mul,mul_zero,zero_add,add_zero,Polynomial.C_ofNat]
  ring

 theorem eval_cancel_H (d : Data) (h : d.Admissible) (z : ℂ) :
    CoverAux.eval d.H z*CoverAux.eval (reducedCritical d) z=
      2*CoverAux.eval d.E z*CoverAux.eval d.N.derivative z-CoverAux.eval d.N z*CoverAux.eval d.E.derivative z := by
  have he := congrArg (fun p : Polynomial ℝ=>CoverAux.eval p z) (cancel_H_polynomial d h)
  simpa only [CoverAux.eval,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.map_mul,
    Polynomial.map_sub,Polynomial.map_ofNat,Polynomial.eval_ofNat] using he

 theorem cover_phase_cancel_H_off (d : Data) (h : d.Admissible) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀v∈upper,Complex.exp (Θ v)=d.phaseExp v)
    {v : ℂ} (hv : v∈upper) (hH : CoverAux.eval d.H (d.z v)≠0) :
    2*CoverAux.eval d.E (d.z v)*reducedY d v*deriv Θ v=
      CoverAux.eval (reducedCritical d) (d.z v)*Primitive.projectionDerivative d.η v := by
  apply mul_left_cancel₀ hH
  calc
    CoverAux.eval d.H (d.z v)*(2*CoverAux.eval d.E (d.z v)*reducedY d v*deriv Θ v)=
      2*CoverAux.eval d.E (d.z v)*d.y v*deriv Θ v := by unfold reducedY Data.y; ring
    _ = _ := cover_phase_differential_upper d h hΘ hexp hv
    _ = CoverAux.eval d.H (d.z v)*(CoverAux.eval (reducedCritical d) (d.z v)*Primitive.projectionDerivative d.η v) := by
      rw [←eval_cancel_H d h]
      ring

/-- Removable double nodes are canceled everywhere, including their zeros.
The continuation argument uses analyticity on the connected upper cover. -/
theorem cover_phase_cancel_H (d : Data) (h : d.Admissible) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀v∈upper,Complex.exp (Θ v)=d.phaseExp v)
    {v : ℂ} (hv : v∈upper) :
    2*CoverAux.eval d.E (d.z v)*reducedY d v*deriv Θ v=
      CoverAux.eval (reducedCritical d) (d.z v)*Primitive.projectionDerivative d.η v := by
  have hp (p : Polynomial ℝ) : AnalyticOnNhd ℂ (fun w=>CoverAux.eval p (d.z w)) upper := by
    apply DifferentiableOn.analyticOnNhd _ upper_open
    intro w hw
    exact (polynomial_cover_hasDerivAt_upper d p hw).differentiableAt.differentiableWithinAt
  have hy : AnalyticOnNhd ℂ (reducedY d) upper := by
    apply DifferentiableOn.analyticOnNhd _ upper_open
    intro w hw
    exact (((hasDerivAt_tipRoot d.η hw).differentiableAt.const_mul (Real.sqrt d.A : ℂ)).mul
      (d.realRoots_differentiable h.η_pos hw)).differentiableWithinAt
  have hz : AnalyticOnNhd ℂ (Primitive.projectionDerivative d.η) upper := by
    apply DifferentiableOn.analyticOnNhd _ upper_open
    intro w hw
    exact (zPrime_differentiable d.η hw).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ (fun w=>2*CoverAux.eval d.E (d.z w)*reducedY d w*deriv Θ w) upper := by
    intro w hw
    exact ((analyticAt_const.mul (hp d.E w hw)).mul (hy w hw)).mul ((hΘ.analyticOnNhd upper_open).deriv w hw)
  have hR : AnalyticOnNhd ℂ (fun w=>CoverAux.eval (reducedCritical d) (d.z w)*Primitive.projectionDerivative d.η w) upper :=
    fun w hw=>(hp (reducedCritical d) w hw).mul (hz w hw)
  have hI : CoverAux.eval d.H (d.z I)≠0 := by simpa only [Data.z_I] using h.H_tip
  have hn := (hp d.H I I_mem_upper).continuousAt.eventually_ne hI
  have he : (fun w=>2*CoverAux.eval d.E (d.z w)*reducedY d w*deriv Θ w) =ᶠ[𝓝 I]
      (fun w=>CoverAux.eval (reducedCritical d) (d.z w)*Primitive.projectionDerivative d.η w) := by
    filter_upwards [hn,upper_open.mem_nhds I_mem_upper] with w hw hwu
    exact cover_phase_cancel_H_off d h hΘ hexp hwu hw
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR upper_convex.isPreconnected I_mem_upper he hv

#print axioms cover_phase_cancel_H
#print axioms cancel_H_polynomial
#print axioms cover_phase_cancel_H_off
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
