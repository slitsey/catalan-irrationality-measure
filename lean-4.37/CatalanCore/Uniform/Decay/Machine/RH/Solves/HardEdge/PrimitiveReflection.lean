module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PrimitiveTrace

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set MeasureTheory

/-- A real analytic hard-edge coefficient gives an unnormalized reflected primitive coefficient. -/
theorem primitive_reflection_of_real_trace {b : ℂ → ℂ} {e : ℝ}
    (hb : AnalyticAt ℂ b (e : ℂ)) (hb0 : b e ≠ 0) (hbe : star (b e) = b e)
    (htrace : ∀ᶠ x : ℝ in 𝓝[<] e, star (b x) = b x) :
    ∀ᶠ z in 𝓝 (e : ℂ), primitiveCoefficient b e (star z) = star (primitiveCoefficient b e z) := by
  have hratio : ∀ᶠ x : ℝ in 𝓝[<] e, star (b x / b e) = b x / b e := by
    filter_upwards [htrace] with x hx
    simp only [star_div₀, hx, hbe]
  have hr := primitive_normalized_reflection (S := Iio e) hb hb0 (fun x hx => ne_of_lt hx)
    (fun x hx t ht => by
      change e + t ^ 2 * (x - e) < e
      have hh := mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) (sub_neg.mpr hx)
      linarith) hratio
  have hc0 : primitiveCoefficient b e e ≠ 0 := by
    rw [primitiveCoefficient_center]
    exact mul_ne_zero (by norm_num) hb0
  have hce : star (primitiveCoefficient b e e) = primitiveCoefficient b e e := by
    rw [primitiveCoefficient_center, star_mul', hbe]
    norm_num
  filter_upwards [hr] with z hz
  rw [star_div₀, hce] at hz
  exact (div_left_inj₀ hc0).mp hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

