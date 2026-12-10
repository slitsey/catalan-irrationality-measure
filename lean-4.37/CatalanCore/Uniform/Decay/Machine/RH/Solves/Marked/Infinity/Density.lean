module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Root
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.GaugeBound

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

noncomputable def rowKernel (p : Beta.Tuple) (e : ℤ) (z : ℂ) : ℂ :=
  ((1 - 1 / z) ^ p.h * z ^ (-p.C) / Beta.sq z) * Beta.z₂ z ^ e

noncomputable def inverseCore (p : Beta.Tuple) (e r : ℤ) (w : ℂ) : ℂ :=
  w ^ (p.C - e - r - 1) * (1 - w) ^ p.h * (1 + inverseRoot w) ^ e / inverseRoot w

theorem inverse_power_balance (C e r : ℤ) {w : ℂ} (hw : w ≠ 0) :
    w ^ 2 * w ^ (C - e - r - 1) = w ^ (-r) * w ^ C * w * w ^ (-e) := by
  have hn : w ^ 2 = w ^ (2 : ℤ) := by simp only [zpow_ofNat]
  rw [hn, ← zpow_add₀ hw]
  calc
    w ^ (2 + (C - e - r - 1)) = w ^ (((-r + C) + 1) + -e) := by congr 1; ring
    _ = w ^ (-r) * w ^ C * w * w ^ (-e) := by
      rw [zpow_add₀ hw, zpow_add₀ hw, zpow_add₀ hw, zpow_one]

theorem inverseCore_eq (p : Beta.Tuple) (e r : ℤ) {w : ℂ} (hw : w ≠ 0)
    (hs : Beta.sq w⁻¹ = w⁻¹ * inverseRoot w) :
    w ^ 2 * inverseCore p e r w = (w⁻¹) ^ r * rowKernel p e w⁻¹ := by
  unfold inverseCore rowKernel
  rw [hs, inverse_z₂ hw hs]
  simp only [one_div, inv_inv, mul_zpow, inv_zpow', neg_neg, div_eq_mul_inv, mul_inv_rev, one_mul]
  have hp := inverse_power_balance p.C e r hw
  linear_combination hp * ((1 - w) ^ p.h * (1 + inverseRoot w) ^ e * (inverseRoot w)⁻¹)

#print axioms inverseCore_eq

theorem inverseCore_analytic (p : Beta.Tuple) (e r : ℤ)
    (hm : 0 ≤ p.C - e - r - 1) {w : ℂ}
    (hq : AnalyticAt ℂ inverseRoot w) (hq0 : inverseRoot w ≠ 0)
    (hU : 1 + inverseRoot w ≠ 0) (h1 : 1 - w ≠ 0) :
    AnalyticAt ℂ (inverseCore p e r) w := by
  exact (((analyticAt_id.zpow_nonneg hm).mul
    ((analyticAt_const.sub analyticAt_id).zpow h1)).mul
      ((analyticAt_const.add hq).zpow hU)).div hq hq0

theorem inverseCore_zero (p : Beta.Tuple) (e r : ℤ)
    (hm : 0 < p.C - e - r - 1) : inverseCore p e r 0 = 0 := by
  simp only [inverseCore, zero_zpow _ (ne_of_gt hm), zero_mul, zero_div]

noncomputable def inverseDensity {P : Parameters} (C : Curve P) (j : ℕ)
    (p : Beta.Tuple) (a : Fin 4) (e r : ℤ) (w : ℂ) : ℂ :=
  inverseGauge C j a w * inverseCore p e r w

theorem inverseDensity_zero {P : Parameters} (C : Curve P) (j : ℕ)
    (p : Beta.Tuple) (a : Fin 4) (e r : ℤ) (hm : 0 < p.C - e - r - 1) :
    inverseDensity C j p a e r 0 = 0 := by
  rw [inverseDensity, inverseCore_zero p e r hm, mul_zero]

theorem inverseDensity_analytic {P : Parameters} (C : Curve P) (j : ℕ)
    (p : Beta.Tuple) (a : Fin 4) (e r : ℤ) (hm : 0 ≤ p.C - e - r - 1) {w : ℂ}
    (hE : AnalyticAt ℂ (inverseGauge C j a) w)
    (hq : AnalyticAt ℂ inverseRoot w) (hq0 : inverseRoot w ≠ 0)
    (hU : 1 + inverseRoot w ≠ 0) (h1 : 1 - w ≠ 0) :
    AnalyticAt ℂ (inverseDensity C j p a e r) w :=
  hE.mul (inverseCore_analytic p e r hm hq hq0 hU h1)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
