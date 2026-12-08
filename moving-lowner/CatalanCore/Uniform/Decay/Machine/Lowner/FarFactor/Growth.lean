module

public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointCost
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Budget

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open Set Filter MeasureTheory
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

/-- A coarse interpolation envelope retaining logarithmic growth in the point.
The n² term is harmless once the far cutoff grows linearly with scale. -/
theorem segmentFactor_growth (K : ℕ) (b : ℂ) :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,0<n → ∀ m≤K*n,∀ z : ℂ,
      segmentFactor m b z≤Real.exp (C*(n:ℝ)^2+C*n*Real.log (1+‖z‖)) := by
  let A : ℝ := 2*(K+1:ℝ)*(‖b‖+2)
  let L : ℕ := 2*K+4
  let C : ℝ := 2*L*(Real.log A+1)
  have hA : 1≤A := by dsimp [A];nlinarith [norm_nonneg b,Nat.cast_nonneg (α:=ℝ) K]
  have hlogA : 0≤Real.log A := Real.log_nonneg hA
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro n hn m hm z
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  let Q : ℝ := A*(n+1:ℝ)*(1+‖z‖)
  have hQ : 1≤Q := by
    have hAn : 1≤A*(n+1:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show (0:ℝ)≤n by positivity)]
    have hm := mul_nonneg (show (0:ℝ)≤A*(n+1:ℝ) by positivity) (norm_nonneg z)
    dsimp [Q]
    nlinarith
  have hc : ((m+1:ℕ):ℝ)≤(K+1:ℝ)*(n+1:ℝ) := by
    have hm' : (m:ℝ)≤K*n := by exact_mod_cast hm
    push_cast
    nlinarith
  have h2c : (2*(m+1:ℕ):ℝ)≤Q := by
    dsimp [Q,A]
    push_cast at hc ⊢
    nlinarith [norm_nonneg b,norm_nonneg z,
      mul_nonneg (show (0:ℝ)≤(K+1:ℝ)*(n+1:ℝ) by positivity) (norm_nonneg z)]
  have hcQ : ((m+1:ℕ):ℝ)≤Q := by nlinarith
  have hratio : (‖z‖+(‖b‖+1))/(1/(2*(m+1:ℕ):ℝ))≤Q := by
    rw [div_div_eq_mul_div,div_one]
    have hnorm : ‖z‖+(‖b‖+1)≤(‖b‖+2)*(1+‖z‖) := by nlinarith [norm_nonneg z,norm_nonneg b]
    have hh := mul_le_mul hc hnorm (by positivity) (by positivity : 0≤(K+1:ℝ)*(n+1:ℝ))
    dsimp [Q,A]
    nlinarith only [hh]
  have hbase : ((m+1:ℕ):ℝ)*((‖z‖+(‖b‖+1))/(1/(2*(m+1:ℕ):ℝ)))^m≤Q*Q^m :=
    mul_le_mul hcQ (pow_le_pow_left₀ (by positivity) hratio m) (by positivity) (by linarith)
  have hpow : segmentFactor m b z≤Q^(L*(n+1)) := by
    calc
      _ ≤ (Q*Q^m)^2*Q := mul_le_mul (pow_le_pow_left₀ (by positivity) hbase 2) h2c (by positivity) (by positivity)
      _ = Q^(2*m+3) := by rw [mul_pow,← pow_mul,← pow_add,← pow_succ];congr 1;omega
      _ ≤ _ := pow_le_pow_right₀ hQ (by dsimp [L];nlinarith)
  apply hpow.trans
  rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hQ),← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hlogn : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by linarith)
  have hlogz : 0≤Real.log (1+‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  have hln : Real.log (n+1:ℝ)≤n := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<n+1 by positivity)
    linarith
  have hdegree : ((L*(n+1):ℕ):ℝ)≤2*L*n := by push_cast;nlinarith
  have hlQ : Real.log Q=Real.log A+Real.log (n+1:ℝ)+Real.log (1+‖z‖) := by
    dsimp [Q]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by linarith) (by positivity)]
  rw [hlQ]
  have hh := mul_le_mul_of_nonneg_right hdegree (show (0:ℝ)≤Real.log A+Real.log (n+1:ℝ)+Real.log (1+‖z‖) by positivity)
  have h1 := mul_le_mul_of_nonneg_left hln (show (0:ℝ)≤2*L*n by positivity)
  have h2 : 0≤2*L*Real.log A*n*(n-1) := by positivity
  have h3 : 0≤2*L*Real.log A*n*Real.log (1+‖z‖) := by positivity
  dsimp [C]
  nlinarith

#print axioms segmentFactor_growth
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor

