module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelOrdersPoint
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.SqrtOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

/-- The model has exactly the four hard-edge orders of the limiting problem. -/
theorem physicalModel_orders (p : Beta.Tuple) {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H (-1)) (hH0 : H (-1) ≠ 0) :
    ∃ B > (0 : ℝ), ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 →
      ∀ sign κ : ℂ, ‖sign‖ = 1 → ‖κ‖ = 1 → ∀ r a,
        ‖physicalModel p sign κ H z r a‖ ≤
          B * (if a = 1 then ‖z + 1‖ ^ (1 / 2 : ℝ) else
            if a = 2 then ‖z + 1‖ ^ (-1 / 2 : ℝ) else 1) := by
  let d := rowCoefficient p H rootCoefficient
  have hR : AnalyticAt ℂ rootCoefficient (-1) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      rootCoefficient_analyticAt_real (by norm_num : (-1 : ℝ) < 0)
  have hd : AnalyticAt ℂ d (-1) :=
    (rowCoefficient_germ p hH hR (by norm_num) (by norm_num) hH0
      (rootCoefficient_ne_of_ne_one (by norm_num))).1
  obtain ⟨hw, hw0, A, hA, hroot⟩ := phaseRoot_orders hH hH0
  have hQ := z₂_continuousAt_neg_one.zpow₀ p.g (Or.inl (Beta.z₂_ne_zero (-1)))
  have hQi := z₂_continuousAt_neg_one.zpow₀ (-p.g) (Or.inl (Beta.z₂_ne_zero (-1)))
  let N : ℂ → ℝ := fun z => ‖Beta.z₂ z ^ p.g‖ + ‖Beta.z₂ z ^ (-p.g)‖ +
    ‖phaseRoot H z‖ + ‖d z‖ + ‖z - 1‖ ^ (1 / 2 : ℝ)
  have hN : ContinuousAt N (-1) :=
    (((hQ.norm.add hQi.norm).add hw.norm).add hd.continuousAt.norm).add sqrt_factor_continuous.continuousAt
  let B := N (-1) + A + 3
  have hN0 : 0 ≤ N (-1) := by dsimp [N]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hAB : A ≤ B := by dsimp [B]; linarith
  have hNB : N (-1) + 1 ≤ B := by dsimp [B]; linarith
  have hn : ∀ᶠ z in 𝓝 (-1 : ℂ), N z ≤ B :=
    (hN.tendsto.eventually (gt_mem_nhds (show N (-1) < N (-1) + 1 by linarith))).mono
      fun _ hz => hz.le.trans hNB
  have hsmall : ∀ᶠ z : ℂ in 𝓝 (-1), ‖z + 1‖ < 1 := by
    have hc : ContinuousAt (fun z : ℂ => ‖z + 1‖) (-1) := by fun_prop
    simpa using hc.eventually (gt_mem_nhds (by norm_num : ‖(-1 : ℂ) + 1‖ < 1))
  refine ⟨B ^ 2, by nlinarith, ?_⟩
  filter_upwards [hroot, hn, hsmall] with z hr hnz hsz
  intro him sign κ hsign hκ r a
  have hz0 : z + 1 ≠ 0 := by intro he; apply him; have hh := congrArg Complex.im he; simpa using hh
  have hm : 1 ≤ ‖z + 1‖ ^ (-1 / 2 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hz0) hsz.le (by norm_num)
  have hparts : ‖Beta.z₂ z ^ p.g‖ ≤ B ∧ ‖Beta.z₂ z ^ (-p.g)‖ ≤ B ∧
      ‖phaseRoot H z‖ ≤ B ∧ ‖d z‖ ≤ B ∧ ‖z - 1‖ ^ (1 / 2 : ℝ) ≤ B := by
    dsimp [N] at hnz
    have hs0 := Real.rpow_nonneg (norm_nonneg (z - 1)) (1 / 2 : ℝ)
    repeat' constructor
    all_goals nlinarith [norm_nonneg (Beta.z₂ z ^ p.g), norm_nonneg (Beta.z₂ z ^ (-p.g)),
      norm_nonneg (phaseRoot H z), norm_nonneg (d z)]
  have hwi : ‖phaseRoot H z‖⁻¹ ≤ B * ‖z + 1‖ ^ (-1 / 2 : ℝ) :=
    hr.2.trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  have hs : ‖Beta.sq z‖ ≤ B * ‖z + 1‖ ^ (1 / 2 : ℝ) := by
    rw [norm_sq_factor]
    exact mul_le_mul_of_nonneg_right hparts.2.2.2.2 (Real.rpow_nonneg (norm_nonneg _) _)
  exact modelFrame_column_orders_point p hsign hκ (hr.1 him) _ hB
    (Real.rpow_nonneg (norm_nonneg _) _) hm hparts.1 hparts.2.1 hparts.2.2.1 hparts.2.2.2.1 hwi hs r a

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
