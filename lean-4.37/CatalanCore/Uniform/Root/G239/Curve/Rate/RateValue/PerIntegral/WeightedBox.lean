module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

 theorem weighted_box_bounds {n : ℕ} (w x lo hi : Fin n → ℝ)
    (hx : ∀ i, lo i≤x i ∧ x i≤hi i) :
    (∑ i, min (w i*lo i) (w i*hi i))≤(∑ i, w i*x i) ∧
    (∑ i, w i*x i)≤∑ i, max (w i*lo i) (w i*hi i) := by
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    by_cases hw : 0≤w i
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hx i).1 hw)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (hx i).2 (le_of_lt (lt_of_not_ge hw)))
  · apply Finset.sum_le_sum
    intro i hi
    by_cases hw : 0≤w i
    · exact (mul_le_mul_of_nonneg_left (hx i).2 hw).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (hx i).1 (le_of_lt (lt_of_not_ge hw))).trans (le_max_left _ _)

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
