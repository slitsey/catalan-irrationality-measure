module

public import CatalanCore.Uniform.Root.G239.Curve.KrawczykIntervals

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

open CatalanCore.Uniform.Decay.CurveSign

theorem preconditioned_abs {n : ℕ} (a : Fin n → ℤ) (b : Fin n → Bounds)
    (x : Fin n → ℝ) (S : ℤ) (hS : 0<S)
    (hx : ∀ k, (liftBounds (b k) S).Contains (x k)) :
    |∑ k, ((a k : ℝ)/(S : ℝ))*x k| ≤
      (magnitude (intervalDot (List.ofFn a) (List.ofFn b)) : ℝ)/(S : ℝ)^2 := by
  have h := RatInterval.contains_sum (fun k =>
    RatInterval.contains_scale (hx k) ((a k : ℚ)/(S : ℚ)))
  rw [preconditioned_sum a b S hS] at h
  have hm := RatInterval.abs_le_magnitude h
  rw [liftBounds_magnitude _ _ (mul_pos hS hS)] at hm
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Int.cast_mul,pow_two] using hm

#print axioms preconditioned_abs

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
