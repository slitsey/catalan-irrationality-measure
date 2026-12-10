module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralPoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Complex
/-- A residual bound gives a norm lower bound without any sheet or sign choice. -/
theorem residual_norm_lower (w : ℂ) (δ : ℝ) (he : ‖1-w^2‖≤δ) : 1-δ≤‖w‖ := by
  have hh : 1≤δ+‖w‖^2 := by
    calc (1:ℝ) = ‖(1-w^2)+w^2‖ := by norm_num
         _ ≤ ‖1-w^2‖+‖w^2‖ := norm_add_le _ _
         _ ≤ δ+‖w‖^2 := by rw [norm_pow]; exact add_le_add he le_rfl
  by_cases h1 : 1≤‖w‖
  · have hδ := (norm_nonneg _).trans he
    linarith
  · have h2 : ‖w‖^2≤‖w‖ := by nlinarith [norm_nonneg w]
    linarith
/-- Residual-only integrand bound for dominated convergence, independent of sign. -/
theorem quotient_norm_bound (K D R v : ℂ) (δ C : ℝ) (hδ : δ<1)
    (he : ‖1-(v*D*R)^2‖≤δ) (hC : ‖K*v‖≤C) : ‖K/(D*R)‖≤C/(1-δ) := by
  let w := v*D*R
  have hl : 1-δ≤‖w‖ := residual_norm_lower w δ he
  have hw : w≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0<1-δ) hl)
  have hD : D≠0 := by intro hz; apply hw; dsimp [w]; rw [hz,mul_zero,zero_mul]
  have hR : R≠0 := by intro hz; apply hw; dsimp [w]; rw [hz,mul_zero]
  have hv : v≠0 := by intro hz; apply hw; dsimp [w]; rw [hz,zero_mul,zero_mul]
  have hid : K/(D*R)=K*v/w := by dsimp [w]; field_simp [hD,hR,hv]
  rw [hid,norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hC) hC (by linarith) hl
 theorem radicand_quotient_bound (K D R S v : ℂ) (δ C : ℝ) (hδ : δ<1)
    (hR : R^2=S) (he : ‖1-v^2*D^2*S‖≤δ) (hC : ‖K*v‖≤C) : ‖K/(D*R)‖≤C/(1-δ) := by
  apply quotient_norm_bound K D R v δ C hδ _ hC
  convert he using 1
  rw [←hR]
  congr 1
  ring
#print axioms residual_norm_lower
#print axioms quotient_norm_bound
#print axioms radicand_quotient_bound
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
