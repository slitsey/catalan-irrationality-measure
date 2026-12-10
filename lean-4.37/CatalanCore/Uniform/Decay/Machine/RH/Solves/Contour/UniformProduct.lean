module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.TransitionLimit
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem uniform_product_limit_on {α : Type*} (S : ℕ → Set α) (F G M N : ℕ → α → Mat)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : ∀ n a, a ∈ S n → ‖M n a‖ ≤ A) (hN : ∀ n a, a ∈ S n → ‖N n a‖ ≤ B)
    (hF : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a ∈ S n, ‖F n a-M n a‖ ≤ ε)
    (hG : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a ∈ S n, ‖G n a-N n a‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ a ∈ S n, ‖F n a*G n a-M n a*N n a‖ ≤ ε := by
  intro ε hε
  let η := min 1 (ε/(A+B+1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η*(A+B+1) ≤ ε := by
    calc
      _ ≤ (ε/(A+B+1))*(A+B+1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hF η hη,hG η hη] with n hnF hnG a ha
  have hb := norm_product_sub_le (F n a) (G n a) (M n a) (N n a) A B η hη.le
    (hnF a ha) (hnG a ha) (hM n a ha) (hN n a ha) hA hB
  have he : η*(B+η)+A*η ≤ η*(A+B+1) := by nlinarith
  exact hb.trans (he.trans hηε)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
