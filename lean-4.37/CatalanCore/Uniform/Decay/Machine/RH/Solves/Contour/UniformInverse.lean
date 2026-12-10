module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.InverseConvergence
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

/-- Uniform inverse convergence also holds when the allowed parameters depend on the index. -/
theorem uniform_inverse_limit_on {α : Type*} (S : ℕ → Set α) (F M : ℕ → α → Mat)
    {B : ℝ} (hB : 1 ≤ B)
    (hFu : ∀ᶠ n : ℕ in atTop, ∀ a ∈ S n, IsUnit (F n a))
    (hMu : ∀ n a, a ∈ S n → IsUnit (M n a))
    (hMi : ∀ n a, a ∈ S n → ‖(M n a)⁻¹‖ ≤ B)
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a ∈ S n, ‖F n a-M n a‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a ∈ S n, ‖(F n a)⁻¹-(M n a)⁻¹‖ ≤ ε := by
  classical
  let F' : ℕ → α → Mat := fun n a => if a ∈ S n then F n a else 1
  let M' : ℕ → α → Mat := fun n a => if a ∈ S n then M n a else 1
  have hFu' : ∀ᶠ n : ℕ in atTop, ∀ a, IsUnit (F' n a) := by
    filter_upwards [hFu] with n hn a
    dsimp only [F']
    split_ifs with h
    · exact hn a h
    · exact isUnit_one
  have hMu' : ∀ n a, IsUnit (M' n a) := by
    intro n a
    dsimp only [M']
    split_ifs with h
    · exact hMu n a h
    · exact isUnit_one
  have hMi' : ∀ n a, ‖(M' n a)⁻¹‖ ≤ B := by
    intro n a
    dsimp only [M']
    split_ifs with h
    · exact hMi n a h
    · simpa using hB
  have hlim' : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a, ‖F' n a-M' n a‖ ≤ ε := by
    intro ε hε
    filter_upwards [hlim ε hε] with n hn a
    dsimp only [F',M']
    split_ifs with h
    · exact hn a h
    · simpa using hε.le
  have hi := uniform_inverse_limit F' M' (le_trans zero_le_one hB) hFu' hMu' hMi' hlim'
  intro ε hε
  filter_upwards [hi ε hε] with n hn a ha
  simpa only [F',M',ha,ite_true] using hn a

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
