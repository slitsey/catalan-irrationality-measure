module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurvePhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurvePositive
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.EndpointCoordinate

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

/-- A principal conformal hard-edge coordinate matches the corrected physical curve phase. -/
theorem curve_endpoint_coordinate {P : Parameters} (C : Curve P) :
    ∃ A B f : ℂ → ℂ, AnalyticAt ℂ A (-1) ∧
      ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1) ∧ B (-1) = 0 ∧
      AnalyticAt ℂ f (-1) ∧ f (-1) = 0 ∧ deriv f (-1) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → 0 < (f z).im ∧
        4 * f z ^ (1 / 2 : ℂ) =
          C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z := by
  obtain ⟨A, B, hA, hAe, hBc, hB0, hd⟩ := corrected_curve_phase C
  obtain ⟨a, b, ha, hb, hbi, hbr, htrace, hmeet⟩ := curve_positive_meet C
  let φ : ℂ → ℂ := fun z => C.g 0 z - C.g 2 z - (P.g0 / P.n0 : ℝ) * B z - A z
  have hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (-1) := by
    have hscale : ContinuousWithinAt (fun z : ℂ => ((P.g0 / P.n0 : ℝ) : ℂ) * B z)
        {z : ℂ | 0 ≤ z.im} (-1) := continuousWithinAt_const.mul hBc
    have h := (((C.g_cont 0 (-1) (by simp)).sub (C.g_cont 2 (-1) (by simp))).sub
      hscale).sub hA.continuousAt.continuousWithinAt
    simpa only [Pi.sub_def] using h
  have hφ0 : φ (-1) = 0 := by simp [φ, hB0, hAe]
  have hφd : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt φ (C.y 0 z - C.y 2 z) z :=
    hd.mono fun z hz him => (hz him).2
  have hbc : b (-1) = (((b (-1)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using hbi)
  have he := endpoint_coordinate (e := (-1 : ℝ)) (c := (b (-1)).re)
    (by simpa using hb) hbr (by simpa using hbc) htrace
    (by simpa using hmeet) (by simpa using hφc) (by simpa using hφ0) (by simpa using hφd)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at he
  obtain ⟨f, hf, hf0, hdf, hcoord⟩ := he
  exact ⟨A, B, f, hA, hBc, hB0, hf, hf0, hdf, hcoord⟩

#print axioms curve_endpoint_coordinate

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


