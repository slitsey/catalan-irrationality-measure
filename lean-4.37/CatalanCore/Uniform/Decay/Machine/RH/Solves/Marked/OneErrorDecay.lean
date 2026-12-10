module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneScalarBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology

theorem oneLogError_exponential_decay (K c : ℝ) (hc : 0 ≤ c) (D E : ℕ → ℝ)
    (hD0 : ∀ j, 0 ≤ D j) (hE0 : ∀ j, 0 ≤ E j)
    (hDexp : Tendsto (fun j : ℕ => D j * Real.exp (c * j)) atTop (𝓝 0))
    (hEexp : Tendsto (fun j : ℕ => E j * Real.exp (c * j)) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => oneLogError K (D j) (E j) * Real.exp (c * j)) atTop (𝓝 0) := by
  have hExp (j : ℕ) : 1 ≤ Real.exp (c * j) := Real.one_le_exp_iff.mpr (mul_nonneg hc (Nat.cast_nonneg j))
  have hD : Tendsto D atTop (𝓝 0) := squeeze_zero hD0
    (fun j => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hExp j) (hD0 j)) hDexp
  have hE : Tendsto E atTop (𝓝 0) := squeeze_zero hE0
    (fun j => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hExp j) (hE0 j)) hEexp
  let r0 : ℝ := K * ‖oneLogDen‖⁻¹ + 1
  let r1 : ℝ := K * ‖oneLogDen‖⁻¹
  let r2 : ℝ := K ^ 2 * ‖2 * oneLogDen ^ 2‖⁻¹ + 1
  have hS : Tendsto (fun j : ℕ => oneLogMajorant K (D j) (E j)) atTop (𝓝 0) := by
    have ht := ((hD.const_mul r0).add (hE.const_mul r1)).add ((hD.mul hE).const_mul r2)
    simp only [mul_zero, zero_add, zero_mul] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun j => by dsimp [oneLogMajorant, r0, r1, r2]; ring)
  have hSexp : Tendsto (fun j : ℕ => oneLogMajorant K (D j) (E j) * Real.exp (c * j)) atTop (𝓝 0) := by
    have ht := ((hDexp.const_mul r0).add (hEexp.const_mul r1)).add ((hD.mul hEexp).const_mul r2)
    simp only [mul_zero, zero_add, zero_mul] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun j => by dsimp [oneLogMajorant, r0, r1, r2]; ring)
  have ht := ((hSexp.const_mul 5).add ((hS.mul hSexp).const_mul 2)).const_mul 4
  simp only [mul_zero, zero_add, zero_mul] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun j => by simp only [oneLogError]; ring)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
