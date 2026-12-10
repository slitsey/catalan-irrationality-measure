module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.DensityTransform
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PiecewiseLocal

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

noncomputable def densityExtension (e : ℤ) (C h : ℕ) (z : ℂ) : ℂ :=
  (2 : ℂ) ^ C * z ^ (e + (C : ℤ) - 1).toNat * (z - 1) ^ (2 * h) / (1 + z ^ 2) ^ (C + h)

theorem analyticAt_densityExtension_zero (e : ℤ) (C h : ℕ) :
    AnalyticAt ℂ (densityExtension e C h) 0 := by
  exact (((analyticAt_const.mul (analyticAt_id.pow _)).mul
    ((analyticAt_id.sub analyticAt_const).pow _)).div
    ((analyticAt_const.add (analyticAt_id.pow 2)).pow _) (by norm_num))

theorem rowDensity_extension {e : ℤ} {C h : ℕ} (hC : 2 ≤ C)
    (hn : 0 ≤ e + (C : ℤ) - 1) {z : ℝ} (hz : z ≠ 0) :
    (rowDensity e C h z : ℂ) =
      (if 0 < z then 1 else -1) * densityExtension e C h (z : ℂ) := by
  have hpow : z * z ^ (e + (C : ℤ) - 2) = z ^ (e + (C : ℤ) - 1) := by
    calc
      _ = z ^ (e + (C : ℤ) - 2 + 1) := by rw [zpow_add₀ hz, zpow_one]; ring
      _ = _ := by congr 1; omega
  have hnat : z ^ (e + (C : ℤ) - 1) = z ^ (e + (C : ℤ) - 1).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hn]
  rw [rowDensity_eq_power hC hz]
  by_cases hp : 0 < z
  · rw [abs_of_pos hp, hpow, hnat, if_pos hp]
    unfold densityExtension
    push_cast
    ring
  · have hm : z < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
    rw [abs_of_neg hm, neg_mul, hpow, hnat, if_neg hp]
    unfold densityExtension
    push_cast
    ring

theorem tendsto_mul_cauchy_density_at_zero {F : ℝ → ℂ} (hF : Integrable F)
    (e : ℤ) (C h : ℕ) (hC : 2 ≤ C) (hn : 0 ≤ e + (C : ℤ) - 1)
    (wNeg wPos : ℂ)
    (hmatch : ∀ᶠ s : ℝ in 𝓝 0,
      (s < 0 → F s = wNeg * (rowDensity e C h s : ℂ)) ∧
      (0 < s → F s = wPos * (rowDensity e C h s : ℂ))) :
    Tendsto (fun z : ℂ => z * cauchy F z) (𝓝 0 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hfNeg : AnalyticAt ℂ (fun z => -wNeg * densityExtension e C h z) 0 :=
    analyticAt_const.mul (analyticAt_densityExtension_zero e C h)
  have hfPos : AnalyticAt ℂ (fun z => wPos * densityExtension e C h z) 0 :=
    analyticAt_const.mul (analyticAt_densityExtension_zero e C h)
  have hlocal : ∀ᶠ s : ℝ in 𝓝 0,
      (s < 0 → F s = -wNeg * densityExtension e C h (s : ℂ)) ∧
      (0 < s → F s = wPos * densityExtension e C h (s : ℂ)) := by
    filter_upwards [hmatch] with s hs
    constructor
    · intro hneg
      rw [hs.1 hneg, rowDensity_extension hC hn (ne_of_lt hneg), if_neg (not_lt_of_ge hneg.le)]
      ring
    · intro hpos
      rw [hs.2 hpos, rowDensity_extension hC hn (ne_of_gt hpos), if_pos hpos, one_mul]
  simpa only [Complex.ofReal_zero, sub_zero] using
    tendsto_mul_cauchy_piecewise_of_germs (x := (0 : ℝ)) hF hfNeg hfPos hlocal

#print axioms tendsto_mul_cauchy_density_at_zero

end CatalanCore.Uniform.Decay.Machine.RH.Beta
