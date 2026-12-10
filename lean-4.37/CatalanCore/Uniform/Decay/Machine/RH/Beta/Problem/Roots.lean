module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

theorem sq_squared (τ : ℂ) : sq τ ^ 2 = τ ^ 2 - 1 := by
  have h (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by
    simpa only [one_div] using Complex.cpow_ofNat_inv_pow z 2
  rw [sq, mul_pow, h, h]
  ring

theorem z₁_mul_z₂ (τ : ℂ) : z₁ τ * z₂ τ = 1 := by
  calc
    z₁ τ * z₂ τ = τ ^ 2 - sq τ ^ 2 := by dsimp [z₁, z₂]; ring
    _ = 1 := by rw [sq_squared]; ring

theorem z₁_ne_zero (τ : ℂ) : z₁ τ ≠ 0 :=
  left_ne_zero_of_mul_eq_one (z₁_mul_z₂ τ)

theorem z₂_ne_zero (τ : ℂ) : z₂ τ ≠ 0 :=
  right_ne_zero_of_mul_eq_one (z₁_mul_z₂ τ)

theorem z₁_add_z₂ (τ : ℂ) : z₁ τ + z₂ τ = 2 * τ := by
  simp only [z₁, z₂]
  ring

/-- The reciprocal-power formula for the two branches. -/
theorem chebyshev_eval_of_roots {a b τ : ℂ} (hab : a * b = 1)
    (hs : a + b = 2 * τ) (n : ℤ) :
    (Polynomial.Chebyshev.T ℂ n).eval τ = (a ^ n + b ^ n) / 2 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have hai : a⁻¹ = b := by
    calc
      a⁻¹ = a⁻¹ * (a * b) := by rw [hab, mul_one]
      _ = b := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have hbi : b⁻¹ = a := by
    calc
      b⁻¹ = b⁻¹ * (b * a) := by rw [mul_comm b a, hab, mul_one]
      _ = a := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  induction n using Polynomial.Chebyshev.induct' with
  | zero => simp
  | one => simp only [Polynomial.Chebyshev.T_one, Polynomial.eval_X, zpow_one]; linear_combination -hs / 2
  | add_two n ih1 ih0 =>
    rw [Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, ih1, ih0]
    simp only [zpow_add₀ ha, zpow_add₀ hb, zpow_ofNat]
    have han : a ^ (n : ℤ) * b * a = a ^ (n : ℤ) := by rw [mul_assoc, mul_comm b a, hab, mul_one]
    have hbn : b ^ (n : ℤ) * a * b = b ^ (n : ℤ) := by rw [mul_assoc, hab, mul_one]
    linear_combination -(a ^ (n : ℤ) * a + b ^ (n : ℤ) * b) * hs / 2 + han / 2 + hbn / 2
  | neg n ih =>
    simpa only [Polynomial.Chebyshev.T_neg, zpow_neg, ← inv_zpow, hai, hbi,
      add_comm] using ih

theorem chebyshev_eval_branches (τ : ℂ) (n : ℤ) :
    (Polynomial.Chebyshev.T ℂ n).eval τ = (z₁ τ ^ n + z₂ τ ^ n) / 2 :=
  chebyshev_eval_of_roots (z₁_mul_z₂ τ) (z₁_add_z₂ τ) n

theorem differentiableOn_sq : DifferentiableOn ℂ sq {z | z.im ≠ 0} := by
  intro τ hτ
  have hm : τ - 1 ∈ Complex.slitPlane := Or.inr (by simpa using hτ)
  have hp : τ + 1 ∈ Complex.slitPlane := Or.inr (by simpa using hτ)
  have h₁ : DifferentiableAt ℂ (fun z : ℂ => (z - 1) ^ (1 / 2 : ℂ)) τ :=
    (differentiableAt_id.sub_const 1).cpow_const hm
  have h₂ : DifferentiableAt ℂ (fun z : ℂ => (z + 1) ^ (1 / 2 : ℂ)) τ :=
    (differentiableAt_id.add_const 1).cpow_const hp
  exact (h₁.mul h₂).differentiableWithinAt

theorem differentiableOn_z₁ : DifferentiableOn ℂ z₁ {z | z.im ≠ 0} :=
  differentiableOn_id.sub differentiableOn_sq

theorem differentiableOn_z₂ : DifferentiableOn ℂ z₂ {z | z.im ≠ 0} :=
  differentiableOn_id.add differentiableOn_sq

#print axioms sq_squared
#print axioms chebyshev_eval_branches

end CatalanCore.Uniform.Decay.Machine.RH.Beta
