module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroDensity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Metric

noncomputable def zeroPolynomialDerivative (B Q : ℕ) (z : ℂ) : ℂ :=
  (B : ℂ) * z ^ (B - 1) * (1 - z) ^ Q - (Q : ℂ) * z ^ B * (1 - z) ^ (Q - 1)

theorem zeroPolynomial_hasDerivAt (B Q : ℕ) (z : ℂ) :
    HasDerivAt (zeroPolynomial B Q) (zeroPolynomialDerivative B Q z) z := by
  unfold zeroPolynomial zeroPolynomialDerivative
  convert ((hasDerivAt_id z).fun_pow B).fun_mul
    (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).fun_pow Q) using 1 <;>
    (try simp only [id_eq, mul_one, zero_sub]) <;> ring

theorem zeroPolynomial_derivative_bound {B Q : ℕ} (hB : 0 < B) {T : ℝ}
    (hT : 0 ≤ T) (hT1 : T ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ T) :
    ‖zeroPolynomialDerivative B Q z‖ ≤ (B + Q : ℝ) * T ^ (B - 1) * (1 + T) ^ Q := by
  have hnorm : ‖(1 : ℂ) - z‖ ≤ 1 + T := (norm_sub_le _ _).trans (by simpa using add_le_add_left hz 1)
  have hpow : T ^ B ≤ T ^ (B - 1) := by
    have hnat : B = (B - 1) + 1 := by omega
    calc
      T ^ B = T ^ (B - 1) * T := by conv_lhs => rw [hnat, pow_succ]
      _ ≤ T ^ (B - 1) := mul_le_of_le_one_right (pow_nonneg hT _) hT1
  have hQ : (1 + T) ^ (Q - 1) ≤ (1 + T) ^ Q :=
    pow_le_pow_right₀ (by linarith : 1 ≤ 1 + T) (Nat.sub_le Q 1)
  calc
    _ ≤ ‖(B : ℂ) * z ^ (B - 1) * (1 - z) ^ Q‖ +
        ‖(Q : ℂ) * z ^ B * (1 - z) ^ (Q - 1)‖ := norm_sub_le _ _
    _ = (B : ℝ) * ‖z‖ ^ (B - 1) * ‖(1 : ℂ) - z‖ ^ Q +
        (Q : ℝ) * ‖z‖ ^ B * ‖(1 : ℂ) - z‖ ^ (Q - 1) := by simp [norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ (B : ℝ) * T ^ (B - 1) * (1 + T) ^ Q +
        (Q : ℝ) * T ^ B * (1 + T) ^ (Q - 1) := by gcongr
    _ ≤ (B : ℝ) * T ^ (B - 1) * (1 + T) ^ Q +
        (Q : ℝ) * T ^ (B - 1) * (1 + T) ^ Q := by gcongr
    _ = _ := by ring

noncomputable def zeroPolynomialLipschitz (B Q : ℕ) (T : NNReal) : NNReal :=
  (B + Q) * T ^ (B - 1) * (1 + T) ^ Q

theorem zeroPolynomial_lipschitz {B Q : ℕ} (hB : 0 < B) (T : NNReal) (hT : T ≤ 1) :
    LipschitzOnWith (zeroPolynomialLipschitz B Q T) (zeroPolynomial B Q) (ball (0 : ℂ) T) := by
  apply (convex_ball (0 : ℂ) (T : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun z _ => (zeroPolynomial_hasDerivAt B Q z).hasDerivWithinAt)
  intro z hz
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  have hzN : ‖z‖ ≤ (T : ℝ) := by
    exact (show ‖z‖ < (T : ℝ) by simpa [mem_ball, dist_eq_norm] using hz).le
  have hT1 : (T : ℝ) ≤ 1 := by exact_mod_cast hT
  simpa [zeroPolynomialLipschitz] using zeroPolynomial_derivative_bound (Q := Q) hB T.coe_nonneg hT1 hzN

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
