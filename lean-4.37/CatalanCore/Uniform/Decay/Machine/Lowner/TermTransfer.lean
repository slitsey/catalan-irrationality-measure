module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperTransfer
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open CatalanLambda.Decay (cexpr)
open scoped BigOperators

theorem helper_term_bound (D : ClassDRationalDesign) (x : ℝ) (γ : ℝ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hpos : ∀ t > (0 : ℝ), 0 < (γ t).im)
    (hcone : ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * |(γ t).im|) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ n : ℕ, 0 < n → ∀ r k : ℕ, ∀ s t : Fin k → ℕ,
      Function.Injective s → Function.Injective t →
      ∀ q : Fin k → ArcLabel D, (∀ l, arcActive D x n r (q l)) →
      arcTerm D γ n r s t q ≤ Real.exp ((2 * k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) *
        cauchyTerm D γ x n r s t q := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := helper_row_det_bound D x γ hB hpos hcone
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  intro n hn r k s t hs ht q hq
  have h₁ := hbound n hn r k s hs q hq
  have h₂ := hbound n hn r k t ht q hq
  let K := Real.exp ((k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1)))
  have hp := mul_le_mul h₁ h₂ (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hW : 0 ≤ ∏ l, ‖arcWeight D γ n r (q l)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hm := mul_le_mul_of_nonneg_left hp hW
  have he : Real.exp ((2 * k : ℝ) * (c₁ + c₂ * Real.log ((k : ℝ) + 1))) = K * K := by
    dsimp [K]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  unfold arcTerm cauchyTerm
  dsimp [K] at hm ⊢
  nlinarith only [hm]

end CatalanCore.Uniform.Decay.Machine.Lowner
