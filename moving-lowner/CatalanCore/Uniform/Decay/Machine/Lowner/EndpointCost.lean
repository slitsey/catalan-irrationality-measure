module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Endpoint
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Filter Set MeasureTheory
open CatalanCore.Decay.TheoremA

private theorem linear_power_eventually {A : ℝ} (hA : 1 ≤ A) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (A * (n + 1 : ℝ)) ^ (K * (n + 1)) ≤ Real.exp (ε * (n : ℝ) ^ 2) := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  filter_upwards [eventually_remainder_le (2 * K) (2 * K * (Real.log A + Real.log 2)) 0 hε,
    eventually_ge_atTop 1] with n hn hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hbase : 0 < A * (n + 1 : ℝ) := by positivity
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (n + 1 : ℝ) ≤ Real.log n + Real.log 2 := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < n + 1) (show (n + 1 : ℝ) ≤ 2 * n by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hh
    linarith
  rw [← Real.exp_log hbase, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul hA0.ne' (by positivity)]
  have h1 : ((K * (n + 1) : ℕ) : ℝ) ≤ 2 * K * n := by push_cast; nlinarith
  have h2 : Real.log A + Real.log (n + 1 : ℝ) ≤ Real.log n + (Real.log A + Real.log 2) := by linarith
  have hh := mul_le_mul h1 h2 (add_nonneg hlogA (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 1))) (by positivity : (0 : ℝ) ≤ 2 * K * n)
  nlinarith only [hh, hn]

theorem segmentFactor_eventually (K : ℕ) (b : ℂ) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ K * n, ∀ z : ℂ, ‖z‖ ≤ R →
      segmentFactor m b z ≤ Real.exp (ε * (n : ℝ) ^ 2) := by
  let A : ℝ := 2 * (K + 1 : ℝ) * (R + ‖b‖ + 2)
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [norm_nonneg b, (Nat.cast_nonneg K : (0 : ℝ) ≤ K), mul_nonneg (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1) (add_nonneg hR (norm_nonneg b))]
  filter_upwards [linear_power_eventually hA (2 * K + 4) hε] with n hn m hm z hz
  let L : ℝ := A * (n + 1 : ℝ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : ((m + 1 : ℕ) : ℝ) ≤ (K + 1 : ℝ) * (n + 1 : ℝ) := by
    have hm' : (m : ℝ) ≤ (K : ℝ) * n := by exact_mod_cast hm
    push_cast; nlinarith
  have h2c : (2 * (m + 1 : ℕ) : ℝ) ≤ L := by dsimp [L,A]; push_cast at hc ⊢; nlinarith [norm_nonneg b]
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hcL : ((m + 1 : ℕ) : ℝ) ≤ L := by nlinarith
  have hratio : (‖z‖ + (‖b‖ + 1)) / (1 / (2 * (m + 1 : ℕ) : ℝ)) ≤ L := by
    rw [div_div_eq_mul_div, div_one]
    dsimp [L,A]
    have hh := mul_le_mul hc (show ‖z‖ + (‖b‖ + 1) ≤ R + ‖b‖ + 2 by linarith) (by positivity) (by positivity : 0 ≤ (K + 1 : ℝ) * (n + 1 : ℝ))
    nlinarith only [hh]
  have hbase : ((m + 1 : ℕ) : ℝ) * ((‖z‖ + (‖b‖ + 1)) / (1 / (2 * (m + 1 : ℕ) : ℝ))) ^ m ≤ L * L ^ m :=
    mul_le_mul hcL (pow_le_pow_left₀ (by positivity) hratio m) (by positivity) (by linarith)
  calc
    _ ≤ (L * L ^ m) ^ 2 * L := mul_le_mul (pow_le_pow_left₀ (by positivity) hbase 2) h2c (by positivity) (by positivity)
    _ = L ^ (2 * m + 3) := by rw [mul_pow, ← pow_mul, ← pow_add, ← pow_succ]; congr 1; omega
    _ ≤ L ^ ((2 * K + 4) * (n + 1)) := pow_le_pow_right₀ hL (by nlinarith)
    _ ≤ _ := hn

/-- Uniform zero-cost replacement of one endpoint atom by a contour-tail variable. -/
theorem weighted_endpoint_eventually (K : ℕ) (b : ℂ) {R L M : ℝ} (hR : 0 ≤ R)
    (V : ℂ → ℝ) (hVcont : Continuous V)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, V (b + (t : ℂ) * Complex.I) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ K * n, ∀ p : Polynomial ℂ, p.natDegree ≤ m →
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ a : ℝ, L ≤ a →
        Real.exp (-(n : ℝ) * a) * ‖p.eval z‖ ^ 2 ≤
          Real.exp (ε * (n : ℝ) ^ 2) *
            ∫ t in Icc (0 : ℝ) 1,
              ‖p.eval (b + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-(n : ℝ) * V (b + (t : ℂ) * Complex.I)) := by
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [segmentFactor_eventually K b hR hε2, eventually_remainder_le 0 (M - L) 0 hε2] with n hn hcost m hm p hp z hz a ha
  have hI : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
      ‖p.eval (b + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-(n : ℝ) * V (b + (t : ℂ) * Complex.I)) := integral_nonneg fun _ => by positivity
  have hc : segmentFactor m b z * Real.exp ((n : ℝ) * (M - L)) ≤ Real.exp (ε * (n : ℝ) ^ 2) := by
    calc
      _ ≤ Real.exp (ε / 2 * (n : ℝ) ^ 2) * Real.exp (ε / 2 * (n : ℝ) ^ 2) :=
        mul_le_mul (hn m hm z hz) (Real.exp_le_exp.mpr (by simpa [mul_comm] using hcost)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact (weighted_endpoint_le p hp b z n V hVcont ha hM).trans (mul_le_mul_of_nonneg_right hc hI)

end CatalanCore.Uniform.Decay.Machine.Lowner

