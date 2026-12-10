module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.FactorContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Orders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Matrix
open scoped Matrix.Norms.Operator

/-- The full physical frame has three bounded columns and one inverse-root column. -/
theorem rawFrame_columns (p : Beta.Tuple) {m : ℂ} (hm : m ≠ 0)
    {H d : ℂ → ℂ} {E : ℂ → Mat} (hH : AnalyticAt ℂ H (-1)) (hH0 : H (-1) ≠ 0)
    (hd : ContinuousAt d (-1)) (hE : ContinuousAt E (-1)) :
    ∃ B > (0 : ℝ), ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ∀ r a,
      ‖rawFrame p m (phaseRoot H z) (d z) (E z) z r a‖ ≤
        if a = 2 then B * ‖z + 1‖ ^ (-1 / 2 : ℝ) else B := by
  obtain ⟨hw, hw0, A, hA, hroot⟩ := phaseRoot_orders hH hH0
  have hscaled := scaledEdge_orders hw hw0 hm
  let C := |columnOrderFactor p d E (-1)| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hfactor : ∀ᶠ z in 𝓝 (-1 : ℂ), columnOrderFactor p d E z ≤ C := by
    apply ((columnOrderFactor_continuousAt p hd hE).tendsto.eventually
      (gt_mem_nhds (show columnOrderFactor p d E (-1) < C by
        dsimp [C]; linarith [le_abs_self (columnOrderFactor p d E (-1))]))).mono
    exact fun _ hz => hz.le
  refine ⟨C * (A + 1), by positivity, ?_⟩
  filter_upwards [hroot, hscaled, hfactor] with z hz hs hf
  intro him r a
  have hcol : ‖rawFrame p m (phaseRoot H z) (d z) (E z) z r a‖ ≤
      columnOrderFactor p d E z * (if a = 2 then ‖phaseRoot H z‖⁻¹ else 1) := by
    have ht := rawFrame_column_orders_point p m (phaseRoot H z) (d z) z (E z)
      (by norm_num : (1 : ℝ) ≤ 2) (inv_nonneg.mpr (norm_nonneg _)) (hs (hz.1 him)).1 r a
    convert ht using 1 <;> dsimp [columnOrderFactor] <;> ring
  by_cases ha : a = 2
  · simp only [if_pos ha] at hcol ⊢
    calc
      _ ≤ columnOrderFactor p d E z * ‖phaseRoot H z‖⁻¹ := hcol
      _ ≤ C * ‖phaseRoot H z‖⁻¹ := mul_le_mul_of_nonneg_right hf (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ C * (A * ‖z + 1‖ ^ (-1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hz.2 hC.le
      _ ≤ C * (A + 1) * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg (z + 1)) (-1 / 2 : ℝ)]
  · simp only [if_neg ha, mul_one] at hcol ⊢
    exact hcol.trans (hf.trans (by nlinarith))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
