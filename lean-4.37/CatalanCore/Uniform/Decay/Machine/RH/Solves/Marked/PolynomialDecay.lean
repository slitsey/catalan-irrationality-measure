module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.PolynomialBound
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.DecayRadius
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.AffineDecay

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology CatalanMeasure.Parametric

theorem polynomial_affine_decay (B Q : ℕ → ℕ) (b q u v c : ℝ) (T : NNReal)
    (hT : 0 < (T : ℝ))
    (hB : ∀ᶠ j : ℕ in atTop, 1 ≤ B j ∧ (B j : ℝ) = b * j + u)
    (hQ : ∀ᶠ j : ℕ in atTop, (Q j : ℝ) = q * j + v)
    (hr : b * Real.log T + q * Real.log (1 + T) + c < 0) :
    Tendsto (fun j : ℕ => (zeroPolynomialLipschitz (B j) (Q j) T : ℝ) *
      Real.exp (c * j)) atTop (𝓝 0) := by
  let r := b * Real.log T + q * Real.log (1 + T) + c
  let d := (u - 1) * Real.log T + v * Real.log (1 + T)
  have ht := (affine_exponential_decay (b + q) (u + v) r hr).mul_const (Real.exp d)
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [hB, hQ] with j hjB hjQ
  have hb1 : ((B j - 1 : ℕ) : ℝ) = (B j : ℝ) - 1 := by
    rw [Nat.cast_sub hjB.1, Nat.cast_one]
  have hp (x : ℝ) (hx : 0 < x) (n : ℕ) : x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
    rw [Real.exp_natCast_mul, Real.exp_log hx]
  simp only [zeroPolynomialLipschitz, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_one]
  rw [hp _ hT, hp _ (by linarith : 0 < 1 + (T : ℝ)), hb1, hjB.2, hjQ]
  simp only [mul_assoc, ← Real.exp_add]
  congr 1
  · ring
  · congr 1
    dsimp [r, d]
    ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
