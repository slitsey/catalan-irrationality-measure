module
public import CatalanCore.Uniform.Decay.Machine.Lowner.TermTransfer
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Budget
public import CatalanCore.Uniform.Decay.Machine.Lowner.ReferencePaths
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Filter CatalanCore.Uniform.Decay.Class

theorem size_log_cost_eventually (c₁ c₂ H : ℝ) (h₁ : 0≤c₁) (h₂ : 0≤c₂) (hH : 0≤H)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k : ℝ)≤H*n →
      Real.exp ((2*k : ℝ)*(c₁+c₂*Real.log (k+1 : ℝ))) ≤ Real.exp (ε*(n : ℝ)^2) := by
  let B : ℝ := c₁+c₂*Real.log (H+1)
  have hlogH : 0≤Real.log (H+1) := Real.log_nonneg (by linarith)
  have hB : 0≤B := by dsimp [B]; exact add_nonneg h₁ (mul_nonneg h₂ hlogH)
  let C : ℝ := 2*H*(B+c₂)
  have hC : 0≤C := by dsimp [C]; positivity
  filter_upwards [Pointwise.quadratic_error_eventually C hC hε,eventually_gt_atTop 0] with n hn hn0 k hk
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn0
  have hln : 0≤Real.log (n+1 : ℝ) := Real.log_nonneg (by linarith)
  have hlog : Real.log (k+1 : ℝ) ≤ Real.log (H+1)+Real.log (n+1 : ℝ) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ)<k+1)
      (show (k+1 : ℝ)≤(H+1)*(n+1 : ℝ) by nlinarith)
    rwa [Real.log_mul (by positivity : H+1≠0) (by positivity : (n+1 : ℝ)≠0)] at hh
  have hL : c₁+c₂*Real.log (k+1 : ℝ) ≤ (B+c₂)*(1+Real.log (n+1 : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left hlog h₂
    have hbn := mul_nonneg hB hln
    dsimp [B] at hbn ⊢
    nlinarith
  have hlogK : 0≤Real.log (k+1 : ℝ) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hleft : 0≤c₁+c₂*Real.log (k+1 : ℝ) := add_nonneg h₁ (mul_nonneg h₂ hlogK)
  have hmul := mul_le_mul (show (2*k : ℝ)≤2*H*n by nlinarith) hL hleft
    (by positivity : 0≤2*H*n)
  apply Real.exp_le_exp.mpr
  apply le_trans _ hn
  dsimp [C]
  nlinarith only [hmul]

theorem helper_term_eventually (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (H : ℝ) (hH : 0≤H)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r k : ℕ, (k : ℝ)≤H*n → ∀ s t : Fin k → ℕ,
      Function.Injective s → Function.Injective t → ∀ q : Fin k → ArcLabel D,
      (∀ j,arcActive D (pt 0) n r (q j)) →
      arcTerm D γ n r s t q ≤ Real.exp (ε*(n : ℝ)^2)*cauchyTerm D γ (pt 0) n r s t q := by
  obtain ⟨B,hB,hcone⟩ := (allowed_path_data hΓ).2.2.2
  obtain ⟨c₁,c₂,h₁,h₂,hbound⟩ := helper_term_bound D (pt 0) γ hB (allowed_path_data hΓ).2.2.1 hcone
  filter_upwards [size_log_cost_eventually c₁ c₂ H h₁ h₂ hH hε,eventually_gt_atTop 0] with n hn hn0 r k hk s t hs ht q hq
  apply (hbound n hn0 r k s t hs ht q hq).trans
  exact mul_le_mul_of_nonneg_right (hn k hk) (by unfold cauchyTerm; positivity)

end CatalanCore.Uniform.Decay.Machine.Lowner

