module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Phase
public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric

/-- The coefficient integral is the primitive of the inverse-square-root sheet difference. -/
theorem primitive_hasDerivAt {b : ℂ → ℂ} {e z : ℂ} {r : ℝ}
    (hb : AnalyticOnNhd ℂ b (ball e r)) (hz : z ∈ ball e r) (hslit : z - e ∈ Complex.slitPlane) :
    HasDerivAt (fun w => (w - e) ^ (1 / 2 : ℂ) * primitiveCoefficient b e w)
      (2 * b z * (z - e) ^ (-1 / 2 : ℂ)) z := by
  have h0 : z - e ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hp := ((hasDerivAt_id z).sub_const e).cpow_const (c := (1 / 2 : ℂ)) hslit
  have hH := primitiveCoefficient_hasDerivAt hb hz
  have hd : HasDerivAt (fun w => (w - e) ^ (1 / 2 : ℂ) * primitiveCoefficient b e w)
      ((1 / 2 : ℂ) * (z - e) ^ (-1 / 2 : ℂ) * primitiveCoefficient b e z +
        (z - e) ^ (1 / 2 : ℂ) * deriv (primitiveCoefficient b e) z) z := by
    rw [hH.deriv]
    convert hp.mul hH using 1 <;> try funext w
    all_goals norm_num [Pi.mul_apply]
  have hsqrt : (z - e) ^ (1 / 2 : ℂ) = (z - e) * (z - e) ^ (-1 / 2 : ℂ) := by
    calc
      _ = (z - e) ^ ((1 : ℂ) + (-1 / 2 : ℂ)) := by congr 1; norm_num
      _ = _ := by rw [Complex.cpow_add _ _ h0, Complex.cpow_one]
  have heq : (1 / 2 : ℂ) * (z - e) ^ (-1 / 2 : ℂ) * primitiveCoefficient b e z +
      (z - e) ^ (1 / 2 : ℂ) * deriv (primitiveCoefficient b e) z =
      2 * b z * (z - e) ^ (-1 / 2 : ℂ) := by
    rw [hsqrt]
    linear_combination ((z - e) ^ (-1 / 2 : ℂ)) * primitiveCoefficient_euler hb hz
  exact hd.congr_deriv heq

/-- The curve's hard-edge Puiseux expansion supplies an analytic square coordinate with nonzero derivative. -/
theorem curve_coordinate {P : CatalanMeasure.Parametric.Parameters} (C : Curve P) :
    ∃ b H f : ℂ → ℂ, AnalyticAt ℂ b (-1) ∧ b (-1) ≠ 0 ∧
      AnalyticAt ℂ H (-1) ∧ H (-1) ≠ 0 ∧ AnalyticAt ℂ f (-1) ∧ f (-1) = 0 ∧ deriv f (-1) ≠ 0 ∧
      (∀ z, 16 * f z = (z + 1) * H z ^ 2) ∧
      ∀ᶠ z in 𝓝[≠] (-1 : ℂ), 0 ≤ z.im →
        C.y 0 z - C.y 2 z = 2 * b z * (z + 1) ^ (-1 / 2 : ℂ) := by
  obtain ⟨a, b, ha, hb, hb0, hmeet⟩ := C.end_neg_one.1
  simp only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add] at ha hb hb0 hmeet
  have hH : AnalyticAt ℂ (primitiveCoefficient b (-1)) (-1) := primitiveCoefficient_analyticAt hb
  have hH0 : primitiveCoefficient b (-1) (-1) ≠ 0 := primitiveCoefficient_ne hb0
  obtain ⟨f, hf, hf0, hdf, heq⟩ := analytic_square_coordinate hH hH0
  refine ⟨b, primitiveCoefficient b (-1), f, hb, hb0, hH, hH0, hf, hf0, hdf, ?_, ?_⟩
  · intro z
    simpa using heq z
  · filter_upwards [hmeet] with z hz
    intro him
    obtain ⟨h0, h2⟩ := hz him
    have hd : C.y 0 z - C.y 2 z = 2 * b z * (z + 1) ^ (-1 / 2 : ℂ) := by
      rw [h0, h2]
      ring
    simpa using hd

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

