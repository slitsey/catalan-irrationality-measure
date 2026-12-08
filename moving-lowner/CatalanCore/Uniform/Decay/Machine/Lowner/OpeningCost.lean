module
public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Gas
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Filter

theorem opening_cost_eventually (C K : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ a k l : ℕ,a≤C*n → k≤K*n → l≤K*n →
      (2 : ℝ)^l*((a+1 : ℕ) : ℝ)^k ≤ Real.exp (ε*(n : ℝ)^2) := by
  filter_upwards [FarFactor.factor_budget_eventually (C+1 : ℝ) 1 (2*K : ℝ) 1
    (by have := Nat.cast_nonneg (α := ℝ) C; linarith) (by norm_num) (by positivity) hε,eventually_gt_atTop 0]
    with n hn hn0 a k l ha hk hl
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn0
  have haR : (a : ℝ)≤C*n := by exact_mod_cast ha
  have hbR : ((a+1 : ℕ) : ℝ)≤1+(C+1 : ℝ)*n+1 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  have htwo : (2 : ℝ)≤1+(C+1 : ℝ)*n+1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  have hkR : (k : ℝ)≤K*n := by exact_mod_cast hk
  have hlR : (l : ℝ)≤K*n := by exact_mod_cast hl
  have hsize : ((l+k : ℕ) : ℝ)≤(2*K : ℝ)*n := by push_cast; nlinarith
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) htwo l)
    (pow_le_pow_left₀ (by positivity) hbR k) (by positivity) (by positivity)).trans
  rw [← pow_add]
  simpa only [pow_one] using hn (l+k) hsize

#print axioms opening_cost_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner
