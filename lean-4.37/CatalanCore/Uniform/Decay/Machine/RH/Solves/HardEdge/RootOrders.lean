module

public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology

noncomputable def phaseRoot (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  (z + 1) ^ (1 / 2 : ℂ) * H z / 4

/-- The chosen root vanishes continuously, is nonzero off the real axis, and has the required inverse-root order. -/
theorem phaseRoot_orders {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (-1)) (hH0 : H (-1) ≠ 0) :
    ContinuousAt (phaseRoot H) (-1) ∧ phaseRoot H (-1) = 0 ∧
      ∃ A > (0 : ℝ), ∀ᶠ z in 𝓝 (-1 : ℂ),
        (z.im ≠ 0 → phaseRoot H z ≠ 0) ∧
        ‖phaseRoot H z‖⁻¹ ≤ A * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
  have hr : ContinuousAt (fun z : ℂ => (z + 1) ^ (1 / 2 : ℂ)) (-1) := by
    have hc : ContinuousAt (fun z : ℂ => z + 1) (-1) := by fun_prop
    exact (Complex.continuousAt_cpow_const_of_re_pos (by norm_num : 0 ≤ ((-1 : ℂ) + 1).re ∨ ((-1 : ℂ) + 1).im ≠ 0)
      (by norm_num : 0 < (1 / 2 : ℂ).re)).comp (f := fun z : ℂ => z + 1) hc
  refine ⟨(hr.mul hH.continuousAt).div_const 4, by norm_num [phaseRoot], ?_⟩
  let B := ‖(H (-1))⁻¹‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hinv : ContinuousAt (fun z => (H z)⁻¹) (-1) := hH.continuousAt.inv₀ hH0
  have hb : ∀ᶠ z in 𝓝 (-1 : ℂ), ‖(H z)⁻¹‖ ≤ B := by
    apply (hinv.norm.tendsto.eventually (gt_mem_nhds (show ‖(H (-1))⁻¹‖ < B by dsimp [B]; linarith))).mono
    exact fun _ hz => hz.le
  refine ⟨4 * B, by positivity, ?_⟩
  filter_upwards [hb, hH.continuousAt.eventually_ne hH0] with z hzb hzH
  constructor
  · intro him
    have hz : z + 1 ≠ 0 := by
      intro he
      apply him
      have hh := congrArg Complex.im he
      simpa using hh
    exact div_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hz)) hzH) (by norm_num)
  · have hn : ‖(z + 1) ^ (1 / 2 : ℂ)‖ = ‖z + 1‖ ^ (1 / 2 : ℝ) := by
      simpa using Complex.norm_cpow_real (z + 1) (1 / 2 : ℝ)
    have hi : ‖phaseRoot H z‖⁻¹ = 4 * ‖(H z)⁻¹‖ * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (norm_nonneg _)]
      simp only [phaseRoot, norm_div, norm_mul, hn, norm_ofNat, norm_inv,
        div_inv_eq_mul, mul_inv_rev, Real.rpow_neg]
      ring
    rw [hi]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzb (by norm_num))
      (Real.rpow_nonneg (norm_nonneg _) _)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


