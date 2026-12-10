module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CurvePhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndpointCoordinate
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.MeetTransform

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

set_option maxHeartbeats 800000 in
theorem curve_endpoint_coordinate_reflection {P : Parameters} (C : Curve P) {e scale : ℝ}
    (right : Bool) (i j : Fin 4) (hscale : 0 < scale)
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hm : MeetAt (1 / 2) e (C.y i) (C.y j))
    (hBand : if right then (∀ᶠ x : ℝ in 𝓝[>] e, star (C.y i x) = C.y j x)
      else (∀ᶠ x : ℝ in 𝓝[<] e, star (C.y i x) = C.y j x))
    (hGap : if right then (∀ᶠ x : ℝ in 𝓝[<] e, (C.y i x).re < (C.y j x).re)
      else (∀ᶠ x : ℝ in 𝓝[>] e, (C.y j x).re < (C.y i x).re)) :
    ∃ A f : ℂ → ℂ, AnalyticAt ℂ A e ∧ A e = C.g i e - C.g j e ∧
      AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      (∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) ∧
      (∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        HasDerivAt (fun w => C.g i w-C.g j w-A w) (C.y i z-C.y j z) z) ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        (if right then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = scale * (C.g i z - C.g j z - A z) := by
  obtain ⟨A, hA, hAe, hc, hd⟩ := corrected_curve_phase C hem he0 he1 i j
  have hm' := meet_scale hm (Complex.ofReal_ne_zero.mpr hscale.ne')
  have hc' : ContinuousWithinAt (fun z => (scale : ℂ) * (C.g i z - C.g j z - A z))
      {z : ℂ | 0 ≤ z.im} (e : ℂ) := continuousWithinAt_const.mul hc
  have hd' : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
      HasDerivAt (fun z => (scale : ℂ) * (C.g i z - C.g j z - A z))
        ((scale : ℂ) * C.y i z - (scale : ℂ) * C.y j z) z := by
    filter_upwards [hd] with z hz
    intro hzim
    convert (hz hzim).const_mul (scale : ℂ) using 1 <;> ring
  have hb' : if right then
      (∀ᶠ x : ℝ in 𝓝[>] e, star ((scale : ℂ) * C.y i x) = (scale : ℂ) * C.y j x)
      else (∀ᶠ x : ℝ in 𝓝[<] e, star ((scale : ℂ) * C.y i x) = (scale : ℂ) * C.y j x) := by
    cases right <;> filter_upwards [hBand] with x hx <;> simpa [map_mul, hx]
  have hg' : if right then
      (∀ᶠ x : ℝ in 𝓝[<] e, ((scale : ℂ) * C.y i x).re < ((scale : ℂ) * C.y j x).re)
      else (∀ᶠ x : ℝ in 𝓝[>] e, ((scale : ℂ) * C.y j x).re < ((scale : ℂ) * C.y i x).re) := by
    cases right <;> filter_upwards [hGap] with x hx
    all_goals simpa using mul_lt_mul_of_pos_left hx hscale
  obtain ⟨f, hf, hfe, hdf, hfs, hcoord⟩ := endpoint_coordinate_reflection right hm' hc'
    (by simp [hAe]) hd' hb' hg'
  exact ⟨A, f, hA, hAe, hf, hfe, hdf, hfs, hd, hcoord⟩

theorem curve_endpoint_coordinate {P : Parameters} (C : Curve P) {e scale : ℝ}
    (right : Bool) (i j : Fin 4) (hscale : 0 < scale)
    (hem : e ≠ -1) (he0 : e ≠ 0) (he1 : e ≠ 1)
    (hm : MeetAt (1 / 2) e (C.y i) (C.y j))
    (hBand : if right then (∀ᶠ x : ℝ in 𝓝[>] e, star (C.y i x) = C.y j x)
      else (∀ᶠ x : ℝ in 𝓝[<] e, star (C.y i x) = C.y j x))
    (hGap : if right then (∀ᶠ x : ℝ in 𝓝[<] e, (C.y i x).re < (C.y j x).re)
      else (∀ᶠ x : ℝ in 𝓝[>] e, (C.y j x).re < (C.y i x).re)) :
    ∃ A f : ℂ → ℂ, AnalyticAt ℂ A e ∧ A e = C.g i e - C.g j e ∧
      AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        (if right then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = scale * (C.g i z - C.g j z - A z) := by
  obtain ⟨A, f, hA, hAe, hf, hfe, hdf, _, _, hside⟩ :=
    curve_endpoint_coordinate_reflection C right i j hscale hem he0 he1 hm hBand hGap
  exact ⟨A, f, hA, hAe, hf, hfe, hdf, hside⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
