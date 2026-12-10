module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.AffineDecay

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology

theorem affine_power_product_decay (A B H : ℕ → ℕ) (a b h u v w c x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hA : ∀ᶠ j : ℕ in atTop, (A j : ℝ) = a * j + u)
    (hB : ∀ᶠ j : ℕ in atTop, (B j : ℝ) = b * j + v)
    (hH : ∀ᶠ j : ℕ in atTop, (H j : ℝ) = h * j + w)
    (hr : a * Real.log x + b * Real.log y + h * Real.log z + c < 0) :
    Tendsto (fun j : ℕ => x ^ A j * y ^ B j * z ^ H j * Real.exp (c * j)) atTop (𝓝 0) := by
  let r := a * Real.log x + b * Real.log y + h * Real.log z + c
  let d := u * Real.log x + v * Real.log y + w * Real.log z
  have he : Tendsto (fun j : ℕ => Real.exp (r * j)) atTop (𝓝 0) := by
    simpa using affine_exponential_decay 0 1 r hr
  have ht := he.mul_const (Real.exp d)
  simp only [zero_mul] at ht
  apply ht.congr'
  filter_upwards [hA, hB, hH] with j hjA hjB hjH
  change Real.exp (r * j) * Real.exp d = x ^ A j * y ^ B j * z ^ H j * Real.exp (c * j)
  have hp (s : ℝ) (hs : 0 < s) (n : ℕ) : s ^ n = Real.exp ((n : ℝ) * Real.log s) := by
    rw [Real.exp_natCast_mul, Real.exp_log hs]
  rw [hp x hx, hp y hy, hp z hz, hjA, hjB, hjH]
  simp only [mul_assoc, ← Real.exp_add]
  congr 1
  dsimp [r, d]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
