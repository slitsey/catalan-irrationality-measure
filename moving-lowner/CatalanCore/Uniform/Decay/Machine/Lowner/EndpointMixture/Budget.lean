module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointCost
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture
open Filter
open CatalanCore.Decay.TheoremA
open scoped ENNReal

noncomputable def allowance (ε : ℝ) (Q : ℕ) : ℝ := ε/(2*(Q+1:ℝ))

 theorem allowance_pos {ε : ℝ} (hε : 0<ε) (Q : ℕ) : 0<allowance ε Q := by
  dsimp [allowance]
  positivity

 theorem mixture_budget (K Q : ℕ) {L ε : ℝ} (hL : 1≤L) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k b : ℕ,k≤K*n → b≤Q →
      ((Q+1:ℕ):ℝ≥0∞)^k *
        ENNReal.ofReal (L*Real.exp (allowance ε Q*(n:ℝ)^2))^b ≤
      ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2)) := by
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hd := allowance_pos hε Q
  have hdid : allowance ε Q*(2*(Q+1:ℝ))=ε := by
    dsimp [allowance]
    exact div_mul_cancel₀ _ (by positivity)
  have hdQ : allowance ε Q*(Q:ℝ)≤ε/2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) Q]
  filter_upwards [eventually_remainder_le 0 ((K:ℝ)*Real.log (Q+1:ℝ))
    ((Q:ℝ)*Real.log L) (show 0<ε/2 by linarith)] with n hn
  intro k b hk hb
  have hkR : (k:ℝ)≤(K:ℝ)*n := by exact_mod_cast hk
  have hbR : (b:ℝ)≤Q := by exact_mod_cast hb
  have hB0 : (0:ℝ)<Q+1 := by positivity
  have hB1 : (1:ℝ)≤Q+1 := by linarith [Nat.cast_nonneg (α:=ℝ) Q]
  have hcost : 0≤L*Real.exp (allowance ε Q*(n:ℝ)^2) := by positivity
  rw [← ENNReal.ofReal_natCast]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [← ENNReal.ofReal_pow hB0.le,
    ← ENNReal.ofReal_pow hcost,← ENNReal.ofReal_mul (pow_nonneg hB0.le _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = Real.exp ((k:ℝ)*Real.log (Q+1:ℝ)+(b:ℝ)*(Real.log L+allowance ε Q*(n:ℝ)^2)) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hB0,
        Real.exp_add,Real.exp_log hL0]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_right hkR (Real.log_nonneg hB1)
      have h2 := mul_le_mul_of_nonneg_right hbR (add_nonneg (Real.log_nonneg hL) (mul_nonneg hd.le (sq_nonneg (n:ℝ))))
      have h3 := mul_le_mul_of_nonneg_right hdQ (sq_nonneg (n:ℝ))
      nlinarith only [hn,h1,h2,h3]

#print axioms mixture_budget
end CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture

