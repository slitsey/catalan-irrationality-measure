module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- Integrating a polynomial sheet approximation costs only its uniform
error times the coefficient bound and the length of the interval. -/
theorem integral_error (y v K H : ℝ → ℂ) (a b L ε : ℝ)
    (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hy : IntervalIntegrable (fun t => K t * y t + H t) MeasureTheory.volume a b)
    (hv : IntervalIntegrable (fun t => K t * v t + H t) MeasureTheory.volume a b)
    (hK : ∀ t ∈ Set.uIcc a b, ‖K t‖ ≤ L)
    (herr : ∀ t ∈ Set.uIcc a b, ‖y t - v t‖ ≤ ε) :
    ‖(∫ t in a..b, K t * y t + H t) - (∫ t in a..b, K t * v t + H t)‖ ≤
      (L * ε) * |b - a| := by
  rw [← intervalIntegral.integral_sub hy hv]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
  have hid : (K t * y t + H t) - (K t * v t + H t) = K t * (y t - v t) := by ring
  rw [hid, norm_mul]
  exact mul_le_mul (hK t ht') (herr t ht') (norm_nonneg _) hL

#print axioms integral_error

end CatalanCore.Uniform.Root.G239.Curve
