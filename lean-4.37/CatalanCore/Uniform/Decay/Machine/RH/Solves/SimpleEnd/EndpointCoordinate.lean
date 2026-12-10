module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Meet
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RealCoordinate
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Coefficient
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PrimitiveTrace

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set

set_option maxHeartbeats 800000 in
theorem endpoint_coordinate_reflection (right : Bool) {y y' φ : ℂ → ℂ} {e : ℝ}
    (hm : MeetAt (1 / 2) e y y')
    (hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (e : ℂ)) (hφ0 : φ e = 0)
    (hφd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt φ (y z - y' z) z)
    (hBand : if right then (∀ᶠ x : ℝ in 𝓝[>] e, star (y x) = y' x)
      else (∀ᶠ x : ℝ in 𝓝[<] e, star (y x) = y' x))
    (hGap : if right then (∀ᶠ x : ℝ in 𝓝[<] e, (y x).re < (y' x).re)
      else (∀ᶠ x : ℝ in 𝓝[>] e, (y' x).re < (y x).re)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      (∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        (if right then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = φ z := by
  rcases hm with ⟨a, b, ha, hb, hb0, hmeet⟩
  let d : ℝ → ℂ := fun x => y x - y' x
  have hR : ∀ᶠ x : ℝ in 𝓝[>] e, d x = 2 * b x * ((x - e : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    have ht := (real_punctured_tendsto e (S := Ioi e) (fun x hx => ne_of_gt hx)).eventually hmeet
    filter_upwards [ht] with x hx
    obtain ⟨hy, hy'⟩ := hx (by simp)
    dsimp only [d]
    rw [hy, hy']
    push_cast
    ring
  have hL : ∀ᶠ x : ℝ in 𝓝[<] e, d x = 2 * b x * ((x - e : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    have ht := (real_punctured_tendsto e (S := Iio e) (fun x hx => ne_of_lt hx)).eventually hmeet
    filter_upwards [ht] with x hx
    obtain ⟨hy, hy'⟩ := hx (by simp)
    dsimp only [d]
    rw [hy, hy']
    push_cast
    ring
  have hBandRe : if right then (∀ᶠ x : ℝ in 𝓝[>] e, (d x).re = 0)
      else (∀ᶠ x : ℝ in 𝓝[<] e, (d x).re = 0) := by
    cases right <;> filter_upwards [hBand] with x hx
    all_goals
      have hh : (y x).re = (y' x).re := by simpa [Complex.star_def] using congrArg Complex.re hx
      simp [d, hh]
  have hGapRe : if right then (∀ᶠ x : ℝ in 𝓝[<] e, (d x).re < 0)
      else (∀ᶠ x : ℝ in 𝓝[>] e, 0 < (d x).re) := by
    cases right
    · exact hGap.mono fun x hx => by simpa [d] using sub_pos.mpr hx
    · exact hGap.mono fun x hx => by simpa [d] using sub_neg.mpr hx
  obtain ⟨A, hA, haxis, hcomponent⟩ := coefficient_axis right hb.continuousAt hb0 hR hL hBandRe hGapRe
  have htrace := coefficient_real_trace right haxis hcomponent
  have hHstar : ∀ᶠ z in 𝓝 (e : ℂ),
      primitiveCoefficient b e (star z) / primitiveCoefficient b e e =
        star (primitiveCoefficient b e z / primitiveCoefficient b e e) := by
    cases right
    · apply primitive_normalized_reflection (S := Iio e) hb hb0 (fun x hx => ne_of_lt hx) ?_ htrace
      intro x hx t ht
      change e + t ^ 2 * (x - e) < e
      have hh := mul_neg_of_pos_of_neg (sq_pos_of_pos ht.1) (sub_neg.mpr hx)
      linarith
    · apply primitive_normalized_reflection (S := Ioi e) hb hb0 (fun x hx => ne_of_gt hx) ?_ htrace
      intro x hx t ht
      change e < e + t ^ 2 * (x - e)
      have hh := mul_pos (sq_pos_of_pos ht.1) (sub_pos.mpr hx)
      linarith
  have hHaxis : primitiveCoefficient b e e = endLeading right ((4 / 3 : ℝ) * A) := by
    rw [primitiveCoefficient_center, haxis]
    cases right <;> simp [endLeading] <;> push_cast <;> ring
  obtain ⟨f, hf, hfe, hdf, hfs, hcoord⟩ := real_axis_coordinate_reflection right
    (primitiveCoefficient_analyticAt hb) (by positivity : 0 < (4 / 3 : ℝ) * A) hHaxis hHstar
  have hident := phase_of_meet_witness hb hmeet hφc hφ0 hφd
  refine ⟨f, hf, hfe, hdf, hfs, ?_⟩
  filter_upwards [hcoord, hident] with z hz hident
  intro hzim
  refine ⟨(hz hzim).1, ?_⟩
  rw [hident hzim]
  exact (hz hzim).2

theorem endpoint_coordinate (right : Bool) {y y' φ : ℂ → ℂ} {e : ℝ}
    (hm : MeetAt (1 / 2) e y y')
    (hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (e : ℂ)) (hφ0 : φ e = 0)
    (hφd : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt φ (y z - y' z) z)
    (hBand : if right then (∀ᶠ x : ℝ in 𝓝[>] e, star (y x) = y' x)
      else (∀ᶠ x : ℝ in 𝓝[<] e, star (y x) = y' x))
    (hGap : if right then (∀ᶠ x : ℝ in 𝓝[<] e, (y x).re < (y' x).re)
      else (∀ᶠ x : ℝ in 𝓝[>] e, (y' x).re < (y x).re)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        (if right then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = φ z := by
  obtain ⟨f, hf, hfe, hdf, _, hside⟩ := endpoint_coordinate_reflection right hm hφc hφ0 hφd hBand hGap
  exact ⟨f, hf, hfe, hdf, hside⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
