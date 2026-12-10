module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.Boundary

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

noncomputable def rowPotential {P : Parameters} (S : PreparedCurve P) (x : ℝ) : ℝ :=
  (S.g 0 x - S.g 2 x).re - P.g0/P.n0 * Real.log ‖Beta.z₂ x‖ +
    P.h0/P.n0 * Real.log |1-1/x| - (P.n0+P.b0+P.q0+P.g0)/P.n0 * Real.log |x|

theorem continuous_real_primitive {P : Parameters} (S : PreparedCurve P) (k : Fin 4) :
    Continuous (fun t : ℝ => S.g k t) :=
  (S.integrals.g_cont k).comp_continuous Complex.continuous_ofReal (fun _ => by simp)

-- These cancellations are the PreparedCurve form of Signs/Row.lean.
theorem row_potential_continuousAt {P : Parameters} (S : PreparedCurve P) {x : ℝ} (hm : x ≠ -1) (hzero : x ≠ 0) (hp : x ≠ 1) :
    ContinuousAt (rowPotential S) x := by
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
    ((continuous_real_primitive S 0).continuousAt.sub (continuous_real_primitive S 2).continuousAt)).sub
    (hz.const_mul _)).add (hcphi.const_mul _)).sub (hcx.const_mul _)

/-- Differentiating the row phase cancels all elementary fields. -/
theorem row_potential_derivative {P : Parameters} (S : PreparedCurve P) (hP : Admissible P) {I : Fin 9} {x : ℝ}
    (hx : x ∈ S.ends.interval I) (hm : x ≠ -1) (hzero : x ≠ 0) (hp : x ≠ 1) :
    HasDerivAt (rowPotential S) ((S.y 0 x).re - (S.y 2 x).re) x := by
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
  have hg₂ : HasDerivAt (fun t : ℝ => S.g 2 t) (S.y 2 x) x := by
    simpa using real_primitive_derivative S hx hm hzero hp 2
  have hxr : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hgD := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((real_primitive_derivative S hx hm hzero hp 0).sub hg₂)
  have hcorr (a : ℝ) : ((a : ℂ) / Beta.sq x).re = a * (1 / Beta.sq x).re := by
    simp [div_eq_mul_inv, Complex.mul_re]
  have hgD' : HasDerivAt (fun t : ℝ => (S.g 0 t - S.g 2 t).re)
      ((S.y 0 x).re - (S.y 2 x).re + (P.g0 / P.n0 : ℝ) * (1 / Beta.sq x).re -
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
    simp only [rowPotential, Real.log_abs]
    rfl
  · simp only [Pi.sub_apply, Pi.div_apply, id_eq]
    push_cast
    field_simp [hn, hzero, sub_ne_zero.mpr hp, hphi]
    <;> ring

end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity


