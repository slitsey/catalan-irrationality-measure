module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Meet
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RealCoordinate
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PrimitiveTrace

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set MeasureTheory
open SimpleEnd (segmentPoint)

/-- The positively oriented hard-edge phase has a principal square coordinate. -/
theorem endpoint_coordinate {a b y y' φ : ℂ → ℂ} {e c : ℝ}
    (hb : AnalyticAt ℂ b (e : ℂ)) (hc : 0 < c) (hbc : b e = (c : ℂ))
    (htrace : ∀ᶠ x : ℝ in 𝓝[<] e, (b x).im = 0)
    (hmeet : ∀ᶠ z in 𝓝[≠] (e : ℂ), 0 ≤ z.im →
      y z = a z + b z * (z - e) ^ (-1 / 2 : ℂ) ∧ y' z = a z - b z * (z - e) ^ (-1 / 2 : ℂ))
    (hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (e : ℂ))
    (hφ0 : φ e = 0)
    (hφd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt φ (y z - y' z) z) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → 0 < (f z).im ∧ 4 * f z ^ (1 / 2 : ℂ) = φ z := by
  have hb0 : b e ≠ 0 := by rw [hbc]; exact Complex.ofReal_ne_zero.mpr hc.ne'
  have hreal : ∀ᶠ x : ℝ in 𝓝[<] e, star (b x / b e) = b x / b e := by
    filter_upwards [htrace] with x hx
    have hbx : star (b x) = b x := by
      apply Complex.ext <;> simp [Complex.star_def, hx]
    simp [map_div, hbx, hbc]
  have hstar := primitive_normalized_reflection (S := Iio e) hb hb0 (fun x hx => ne_of_lt hx)
    (fun x hx t ht => by
      change e + t ^ 2 * (x - e) < e
      have hh := mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) (sub_neg.mpr hx)
      linarith) hreal
  have haxis : primitiveCoefficient b e e = ((4 * c : ℝ) : ℂ) := by
    rw [primitiveCoefficient_center, hbc]
    push_cast
    ring
  obtain ⟨f, hf, hf0, hdf, hcoord⟩ := real_axis_coordinate
    (primitiveCoefficient_analyticAt hb) (by positivity : 0 < 4 * c) haxis hstar
  refine ⟨f, hf, hf0, hdf, ?_⟩
  filter_upwards [hcoord, phase_of_meet_witness hb hmeet hφc hφ0 hφd] with z hz hφ
  intro him
  exact ⟨(hz him).1, (hz him).2.trans (hφ him).symm⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
