module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ReciprocalRoot
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Analytic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set Metric CatalanMeasure.Parametric

noncomputable def regularCorrection (P : Parameters) (z : ℂ) : ℂ :=
  -((P.h0 / P.n0 : ℝ) : ℂ) / (z - 1) +
    (((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) : ℂ) / z

/-- Separate the square-root correction and analytic rational correction from the curve phase at minus one. -/
theorem corrected_curve_phase_with_derivative {P : Parameters} (C : Curve P) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (-1) ∧ A (-1) = C.g 0 (-1) - C.g 2 (-1) ∧
      ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) ∧ B (-1) = 0 ∧
      (∀ᶠ z in 𝓝 (-1 : ℂ), HasDerivAt A (regularCorrection P z) z) ∧
      ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt B (1 / Beta.sq z) z ∧
        HasDerivAt (fun w => C.g 0 w - C.g 2 w - (P.g0 / P.n0 : ℝ) * B w - A w)
          (C.y 0 z - C.y 2 z) z := by
  obtain ⟨b, hb, hb0, heq⟩ := reciprocal_root_coefficient
  obtain ⟨r, hr, hball⟩ := hb.exists_ball_analyticOnNhd
  let B : ℂ → ℂ := localPhase b (-1)
  have hB : ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) :=
    (localPhase_continuousAt hb).continuousWithinAt
  have hB0 : B (-1) = 0 := localPhase_center b (-1)
  have hBd : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt B (1 / Beta.sq z) z := by
    filter_upwards [ball_mem_nhds (-1 : ℂ) hr] with z hz
    intro him
    have hs : z - (-1 : ℂ) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      right
      simpa using ne_of_gt him
    have hh := localPhase_hasDerivAt hball hz hs
    simpa only [sub_neg_eq_add, heq z him] using hh
  let R : ℂ → ℂ := regularCorrection P
  have hR : AnalyticAt ℂ R (-1) := by
    dsimp [R, regularCorrection]
    exact (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)).add
      (analyticAt_const.div analyticAt_id (by norm_num))
  obtain ⟨A, hA, hAe, hAd⟩ := SimpleEnd.analytic_primitive_germ hR (C.g 0 (-1) - C.g 2 (-1))
  refine ⟨A, B, hA, hAe, hB, hB0, hAd, ?_⟩
  filter_upwards [hBd, hAd] with z hz hAz
  intro him
  refine ⟨hz him, ?_⟩
  have hd := (((C.g_deriv 0 z him).sub (C.g_deriv 2 z him)).sub ((hz him).const_mul ((P.g0 / P.n0 : ℝ) : ℂ))).sub hAz
  convert hd using 1 <;> simp [R, regularCorrection, Pi.sub_def] <;> ring
theorem corrected_curve_phase {P : Parameters} (C : Curve P) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A (-1) ∧ A (-1) = C.g 0 (-1) - C.g 2 (-1) ∧
      ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) ∧ B (-1) = 0 ∧
      ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt B (1 / Beta.sq z) z ∧
        HasDerivAt (fun w => C.g 0 w - C.g 2 w - (P.g0 / P.n0 : ℝ) * B w - A w)
          (C.y 0 z - C.y 2 z) z := by
  obtain ⟨A, B, hA, hAe, hB, hB0, _, hd⟩ := corrected_curve_phase_with_derivative C
  exact ⟨A, B, hA, hAe, hB, hB0, hd⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

