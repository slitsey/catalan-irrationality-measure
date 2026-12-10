module

public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology

theorem affine_exponential_decay (a d r : ℝ) (hr : r < 0) :
    Tendsto (fun j : ℕ => (a * j + d) * Real.exp (r * j)) atTop (𝓝 0) := by
  have hρ : |Real.exp r| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr hr
  have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hρ
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hρ
  have h := (h1.const_mul a).add (h0.const_mul d)
  simpa only [pow_zero, one_mul, pow_one, mul_zero, zero_add, Real.exp_mul_natCast,
    add_mul, mul_assoc] using h

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
