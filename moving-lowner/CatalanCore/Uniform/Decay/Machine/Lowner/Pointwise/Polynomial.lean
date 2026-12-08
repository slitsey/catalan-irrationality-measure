module

public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Potential

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open NodeEnergy

/-- Far-point logarithmic errors are retained as a fixed polynomial weight,
while their scale-only part is suitable for the subquadratic error budget. -/
theorem potential_error_polynomial (K : ℝ) (hK : 0≤K) :
    ∃ p : ℕ,∀ n : ℕ,∀ z : ℂ,
      Real.exp (K*potentialWindow n z) ≤
        Real.exp (K*(1+Real.log (n+1:ℝ)))*(1+‖z‖)^p := by
  refine ⟨⌈K⌉₊,?_⟩
  intro n z
  have hp : K≤(⌈K⌉₊:ℝ) := Nat.le_ceil K
  have hlog : 0≤Real.log (1+‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hp hlog)
  have hpow : Real.exp ((⌈K⌉₊:ℝ)*Real.log (1+‖z‖))=(1+‖z‖)^⌈K⌉₊ := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [hpow] at he
  unfold potentialWindow
  rw [mul_add,Real.exp_add]
  exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

#print axioms potential_error_polynomial
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
