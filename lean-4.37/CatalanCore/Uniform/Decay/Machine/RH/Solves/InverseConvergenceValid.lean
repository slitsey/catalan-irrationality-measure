module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.InverseConvergence

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves
open Filter Topology Matrix
open scoped Matrix.Norms.Operator

/-- Uniform inverse convergence also allows size-dependent admissible parameters. -/
theorem uniform_inverse_limit_valid {α : Type} (valid : ℕ → α → Prop)
    (F M : ℕ → α → Mat) {B : ℝ} (hB : 0 ≤ B)
    (hFu : ∀ᶠ n : ℕ in atTop, ∀ a, valid n a → IsUnit (F n a))
    (hMu : ∀ n a, valid n a → IsUnit (M n a))
    (hMi : ∀ n a, valid n a → ‖(M n a)⁻¹‖ ≤ B)
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a, valid n a → ‖F n a - M n a‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a, valid n a → ‖(F n a)⁻¹ - (M n a)⁻¹‖ ≤ ε := by
  classical
  let F' : ℕ → α → Mat := fun n a => if valid n a then F n a else 1
  let M' : ℕ → α → Mat := fun n a => if valid n a then M n a else 1
  have hFu' : ∀ᶠ n : ℕ in atTop, ∀ a, IsUnit (F' n a) := by
    filter_upwards [hFu] with n hn a
    by_cases ha : valid n a <;> simp only [F', ha, ite_true, ite_false]
    · exact hn a ha
    · exact isUnit_one
  have hMu' : ∀ n a, IsUnit (M' n a) := by
    intro n a
    by_cases ha : valid n a <;> simp only [M', ha, ite_true, ite_false]
    · exact hMu n a ha
    · exact isUnit_one
  have hMi' : ∀ n a, ‖(M' n a)⁻¹‖ ≤ max B 1 := by
    intro n a
    by_cases ha : valid n a
    · simpa only [M', ha, ite_true] using (hMi n a ha).trans (le_max_left B 1)
    · simp [M', ha, le_max_right B 1]
  have hlim' : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a, ‖F' n a - M' n a‖ ≤ ε := by
    intro ε hε
    filter_upwards [hlim ε hε] with n hn a
    by_cases ha : valid n a
    · simpa only [F', M', ha, ite_true] using hn a ha
    · simp [F', M', ha, hε.le]
  have hh := uniform_inverse_limit F' M' (le_trans hB (le_max_left B 1)) hFu' hMu' hMi' hlim'
  intro ε hε
  filter_upwards [hh ε hε] with n hn a ha
  simpa only [F', M', ha, ite_true] using hn a

#print axioms uniform_inverse_limit_valid

end CatalanCore.Uniform.Decay.Machine.RH.Solves
