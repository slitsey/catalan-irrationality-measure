module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Fields
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Column
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Real

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The row phase is continuous away from the three fixed endpoints. -/
theorem continuousAt_rowPhase {x : ℝ} (hm : x ≠ -1) (hzero : x ≠ 0) (hp : x ≠ 1) :
    ContinuousAt C.rowPhase x := by
  have hz := (Beta.hasDerivAt_real_log_z₂ hm hp).continuousAt
  have hphi : 1 - 1 / x ≠ 0 := by
    intro h
    apply hp
    field_simp [hzero] at h
    linarith
  have hcphi : ContinuousAt (fun t : ℝ => Real.log |1 - 1 / t|) x := by
    simp only [Real.log_abs]
    exact (continuousAt_const.sub (continuousAt_const.div continuousAt_id hzero)).log hphi
  have hcx : ContinuousAt (fun t : ℝ => Real.log |t|) x := by
    simpa only [Real.log_abs] using Real.continuousAt_log hzero
  exact (((Complex.continuous_re.continuousAt.comp
    ((C.continuous_real_g 0).continuousAt.sub (C.continuous_real_g 2).continuousAt)).sub
    (hz.const_mul _)).add (hcphi.const_mul _)).sub (hcx.const_mul _)

/-- Differentiating the row phase cancels all elementary fields. -/
theorem hasDerivAt_rowPhase (hP : Admissible P) {I : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval I) (hm : x ≠ -1) (hzero : x ≠ 0) (hp : x ≠ 1) :
    HasDerivAt C.rowPhase ((C.y 0 x).re - (C.y 2 x).re) x := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP.1
  have hphi : 1 - 1 / x ≠ 0 := by
    intro h
    apply hp
    field_simp [hzero] at h
    linarith
  have hphiD := ((hasDerivAt_const x (1 : ℝ)).sub
    ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hzero)).log hphi
  have hxD := (hasDerivAt_id x).log hzero
  have hzD := Beta.hasDerivAt_real_log_z₂ hm hp
  have hg₂ : HasDerivAt (fun t : ℝ => C.g 2 t) (C.y 2 x) x := by
    simpa using C.hasDerivAt_real_g hx hm hzero hp 2
  have hxr : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hgD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((C.hasDerivAt_real_g hx hm hzero hp 0).sub hg₂)
  have hcorr (a : ℝ) : ((a : ℂ) / Beta.sq x).re = a * (1 / Beta.sq x).re := by
    simp [div_eq_mul_inv, Complex.mul_re]
  have hgD' : HasDerivAt (fun t : ℝ => (C.g 0 t - C.g 2 t).re)
      ((C.y 0 x).re - (C.y 2 x).re + (P.g0 / P.n0 : ℝ) * (1 / Beta.sq x).re -
        (P.h0 / P.n0 : ℝ) / (x - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / x) x := by
    convert hgD using 1
    · rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Complex.reCLM_apply,
        Complex.add_re, Complex.sub_re, sub_zero, hxr,
        ← Complex.ofReal_div, Complex.ofReal_re, hcorr]
      ring
  have hd := ((hgD'.sub (hzD.const_mul (P.g0 / P.n0 : ℝ))).add
    (hphiD.const_mul (P.h0 / P.n0 : ℝ))).sub
    (hxD.const_mul ((P.n0 + P.b0 + P.q0 + P.g0) / P.n0 : ℝ))
  convert hd using 1
  · funext t
    simp only [rowPhase, Real.log_abs]
    rfl
  · simp only [Pi.sub_apply, Pi.div_apply, id_eq]
    push_cast
    field_simp [hn, hzero, sub_ne_zero.mpr hp, hphi]
    <;> ring

end Curve
end CatalanCore.Uniform.Decay.Machine.RH

