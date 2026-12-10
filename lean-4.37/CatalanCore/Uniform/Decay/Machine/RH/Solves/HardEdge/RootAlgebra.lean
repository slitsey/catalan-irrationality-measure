module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RootContinuation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex

theorem principal_half_square (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
  simpa only [one_div] using Complex.cpow_ofNat_inv_pow z 2

/-- Both analytic contour continuations solve the same spectral quadratic. -/
theorem continued_sq_squared (left : Bool) (z : ℂ) :
    (if left then Beta.negativeSq z else Beta.cutSq z) ^ 2 = z ^ 2 - 1 := by
  have hh (w : ℂ) : Complex.sqrt w ^ 2 = w := by
    simpa only [Complex.sqrt, one_div] using principal_half_square w
  cases left
  · simp only [Bool.false_eq_true, ite_false, Beta.cutSq, mul_pow, Complex.I_sq, hh]
    ring
  · simp only [ite_true, Beta.negativeSq, mul_pow, neg_sq, hh]
    ring

theorem root_sum_ne {s z : ℂ} (h : s ^ 2 = z ^ 2 - 1) : z + s ≠ 0 := by
  have he : (z - s) * (z + s) = 1 := by linear_combination -h
  exact right_ne_zero_of_mul_eq_one he

theorem continued_sq_ne {s z : ℂ} (h : s ^ 2 = z ^ 2 - 1) (hm : z ≠ -1) (hp : z ≠ 1) : s ≠ 0 := by
  intro hs
  have he : (z - 1) * (z + 1) = 0 := by rw [hs] at h; linear_combination -h
  rcases mul_eq_zero.mp he with he | he
  · exact hp (sub_eq_zero.mp he)
  · apply hm
    linear_combination he

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

