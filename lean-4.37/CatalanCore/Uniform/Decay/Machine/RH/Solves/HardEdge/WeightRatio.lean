module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightDefs

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex

/-- Separate the nominal integer exponents from the bounded offset in the analytic row weight. -/
theorem rowCoefficient_split (p p₀ : Beta.Tuple) (H R : ℂ → ℂ) {z : ℂ} (h c : ℤ)
    (hh : p.h = p₀.h + h) (hc : p.C = p₀.C + c)
    (hz : z ≠ 0) (hbase : 1 - 1 / z ≠ 0) :
    rowCoefficient p H R z = rowCoefficient p₀ H R z * (1 - 1 / z) ^ h * z ^ (-c) := by
  have hp : (1 - 1 / z) ^ p.h = (1 - 1 / z) ^ p₀.h * (1 - 1 / z) ^ h := by
    rw [hh, zpow_add₀ hbase]
  have hpc : -p.C = -p₀.C + -c := by omega
  have hq : z ^ (-p.C) = z ^ (-p₀.C) * z ^ (-c) := by rw [hpc, zpow_add₀ hz]
  dsimp only [rowCoefficient]
  rw [hp, hq]
  ring

/-- Integer powers in the nominal factor can be written in any chosen analytic logarithm germs. -/
theorem nominal_factor_exp (a z L M : ℂ) (h c : ℤ) (hL : Complex.exp L = a) (hM : Complex.exp M = z) :
    a ^ h * z ^ (-c) = Complex.exp ((h : ℂ) * L - (c : ℂ) * M) := by
  rw [Complex.exp_sub, Complex.exp_intCast_mul, Complex.exp_intCast_mul, hL, hM]
  simp [_root_.zpow_neg, div_eq_mul_inv]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
