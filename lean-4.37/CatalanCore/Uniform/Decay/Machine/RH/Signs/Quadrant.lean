module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Primitive

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric

/-- A primitive with analytic differential extends through the vertex of a quadrant. -/
theorem exists_analytic_quadrant_extension {f F : ℂ → ℂ}
    (hf : ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ w.re → 0 ≤ w.im →
      ContinuousWithinAt f {v | 0 ≤ v.re ∧ 0 ≤ v.im} w) (hF : AnalyticAt ℂ F 0)
    (hder : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < w.re → 0 < w.im → HasDerivAt f (F w) w) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      (deriv G =ᶠ[𝓝 0] F) ∧ ∀ᶠ w in 𝓝 (0 : ℂ), 0 ≤ w.re → 0 ≤ w.im → f w = G w := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hF.eventually_analyticAt.and (hder.and hf))
  let U : Set ℂ := ball 0 r ∩ {w | 0 < w.re ∧ 0 < w.im}
  let V : Set ℂ := ball 0 r ∩ {w | 0 ≤ w.re ∧ 0 ≤ w.im}
  have hUo : IsOpen U := isOpen_ball.inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im))
  have hUc : IsPreconnected U := ((convex_ball (0 : ℂ) r).inter
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))).isPreconnected
  have hcl : closure {w : ℂ | 0 < w.re ∧ 0 < w.im} = {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im} := by
    change closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) = Ici (0 : ℝ) ×ℂ Ici (0 : ℝ)
    simp only [Complex.closure_reProdIm, closure_Ioi]
  have hVcl : V ⊆ closure U := by
    intro w hw
    apply isOpen_ball.inter_closure
    exact ⟨hw.1, hcl.symm ▸ hw.2⟩
  obtain ⟨G, hG, heq, hDer⟩ := exists_analytic_extension_of_derivative (f := f) (F := F) (U := U) (V := V) hr
    (fun w hw => (hb hw).1.differentiableAt.differentiableWithinAt) hUo hUc
    (fun w hw => ⟨hw.1, le_of_lt hw.2.1, le_of_lt hw.2.2⟩)
    inter_subset_left hVcl (fun w hw => ((hb hw.1).2.2 hw.2.1 hw.2.2).mono inter_subset_right)
    (fun w hw => (hb hw.1).2.1 hw.2.1 hw.2.2)
  refine ⟨G, hG, ?_, ?_⟩
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw
    exact (hDer w hw).deriv
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw hre him
    exact heq ⟨hw, hre, him⟩

end CatalanCore.Uniform.Decay.Machine.RH


