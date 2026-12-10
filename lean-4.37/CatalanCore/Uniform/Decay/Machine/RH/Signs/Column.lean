module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Boundary

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The continuous real trace of each primitive. -/
theorem continuous_real_g (k : Fin 4) : Continuous (fun x : ℝ => C.g k x) :=
  (C.g_cont k).comp_continuous Complex.continuous_ofReal (by intro x; simp)

/-- The column phase is continuous away from the two weight endpoints. -/
theorem continuousAt_colPhase {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt C.colPhase x := by
  unfold colPhase
  exact ((Complex.continuous_re.continuousAt.comp ((C.continuous_real_g 2).continuousAt.sub
    (C.continuous_real_g 3).continuousAt)).add
    ((Real.continuousAt_log (ne_of_gt hx.1)).const_mul _)).add
    (((continuousAt_const.sub continuousAt_id).log (by change (1 : ℝ) - x ≠ 0; linarith [hx.2])).const_mul _)

/-- The derivative of the column phase is the difference of its sheets. -/
theorem hasDerivAt_colPhase {I : Fin 9} {x : ℝ} (hx : x ∈ C.interval I)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt C.colPhase ((C.y 2 x).re - (C.y 3 x).re) x := by
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hxne
  have hxC1 : (x : ℂ) - 1 ≠ 0 := by
    intro h
    have : (x : ℂ) = 1 := sub_eq_zero.mp h
    have : x = 1 := by exact_mod_cast this
    linarith
  obtain ⟨F₂, hF₂, he₂⟩ := (C.y_real I x hx hxne 2).1
  obtain ⟨F₃, hF₃, he₃⟩ := (C.y_real I x hx hxne 3).1
  have hval₂ : F₂ x = C.y 2 x := ((he₂.self_of_nhds) (by simp)).symm
  have hval₃ : F₃ x = C.y 3 x := ((he₃.self_of_nhds) (by simp)).symm
  have hd₂ : HasDerivAt (fun t : ℝ => C.g 2 t) (C.y 2 x) x := by
    rw [← hval₂]
    apply hasDerivAt_real_boundary (C.g_cont 2) hF₂
    filter_upwards [he₂] with z hz hzim
    simpa [hz (le_of_lt hzim)] using C.g_deriv 2 z hzim
  let D : ℂ → ℂ := fun z => F₃ z + (P.b0 / P.n0 : ℝ) / z +
    (P.q0 / P.n0 : ℝ) / (z - 1)
  have hDa : AnalyticAt ℂ D (x : ℂ) := by
    exact (hF₃.add (analyticAt_const.mul (analyticAt_id.inv hxC))).add
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv hxC1))
  have hd₃ : HasDerivAt (fun t : ℝ => C.g 3 t) (D x) x := by
    apply hasDerivAt_real_boundary (C.g_cont 3) hDa
    filter_upwards [he₃] with z hz hzim
    simpa [D, hz (le_of_lt hzim), add_assoc] using C.g_deriv 3 z hzim
  have hbase := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd₂.sub hd₃)
  have hlog₀ := ((hasDerivAt_id x).log (ne_of_gt hx0)).const_mul (P.b0 / P.n0 : ℝ)
  have hlog₁ := (( (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
    (show (1 : ℝ) - x ≠ 0 by linarith)).const_mul (P.q0 / P.n0 : ℝ)
  have hDv : (D x).re = (C.y 3 x).re + (P.b0 / P.n0 : ℝ) / x +
      (P.q0 / P.n0 : ℝ) / (x - 1) := by
    dsimp [D]
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; rfl]
    simp only [← Complex.ofReal_div, Complex.add_re, Complex.ofReal_re, hval₃]
  convert (hbase.add hlog₀).add hlog₁ using 1
  · rfl
  · simp only [Function.comp_apply, Complex.reCLM_apply, Complex.sub_re, hDv, id_eq, Pi.sub_apply]
    generalize (P.b0 : ℝ) / (P.n0 : ℝ) = bb
    generalize (P.q0 : ℝ) / (P.n0 : ℝ) = qq
    field_simp [hxne, sub_ne_zero.mpr (ne_of_lt hx1), sub_ne_zero.mpr (ne_of_gt hx1)]
    <;> ring

end Curve
end CatalanCore.Uniform.Decay.Machine.RH



