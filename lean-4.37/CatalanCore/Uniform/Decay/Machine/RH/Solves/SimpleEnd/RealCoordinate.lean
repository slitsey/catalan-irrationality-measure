module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Cubic
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Scalar
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Branch
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RootSymmetry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Orientation

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

set_option maxHeartbeats 600000 in
theorem real_axis_coordinate_reflection {h : ℂ → ℂ} {e a : ℝ} (right : Bool)
    (hh : AnalyticAt ℂ h (e : ℂ)) (ha : 0 < a) (haxis : h e = endLeading right a)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), h (star z) / h e = star (h z / h e)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      (∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z)) ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        (if right then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = (z - e) ^ (3 / 2 : ℂ) * h z := by
  have hh0 : h e ≠ 0 := by rw [haxis]; exact endLeading_ne right ha
  have hc3 : (endMultiplier right a : ℂ) ^ 3 = (9 / 4 : ℂ) * h e ^ 2 := by
    rw [haxis]
    exact endMultiplier_cube right ha
  obtain ⟨f, hf, hfe, hdf, hform, _⟩ := cubic_coordinate_with_deriv hh hh0 hc3
  have hu : ContinuousAt (fun z => h z / h e) (e : ℂ) := hh.continuousAt.div_const _
  have hue : h e / h e = 1 := div_self hh0
  have hfs : ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z) :=
    explicit_coordinate_reflection hu hue hstar hform
  have hside : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
      (if right then (f z).im < 0 else 0 < (f z).im) := by
    cases right
    · exact coordinate_upper_orientation hf hdf (by simpa [endMultiplier] using endScale_pos ha) hfs
    · exact coordinate_lower_orientation hf hdf (by simpa [endMultiplier] using neg_neg_of_pos (endScale_pos ha)) hfs
  refine ⟨f, hf, hfe, ?_, hfs, ?_⟩
  · rw [hdf]
    exact Complex.ofReal_ne_zero.mpr (endMultiplier_ne right ha)
  filter_upwards [hside, principal_unit_root hu hue] with z hside hunit
  intro hzim
  refine ⟨hside hzim, ?_⟩
  let w : ℂ := z - e
  let q : ℂ := exp ((2 / 3 : ℂ) * log (h z / h e))
  have hw : 0 < w.im := by simpa [w] using hzim
  have hq : 0 < q.re := hunit.1
  have hqp : q ^ (3 / 2 : ℂ) = h z / h e := hunit.2
  have hA0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  cases right
  · have hff : f z = (endScale a : ℂ) * (w * q) := by
      rw [hform]
      dsimp [endMultiplier, w, q]
      ring
    have himf : (f z).im = endScale a * (w * q).im := by rw [hff]; simp
    have hprod : 0 < (w * q).im :=
      (mul_pos_iff_of_pos_left (endScale_pos ha)).mp (by rw [← himf]; exact hside hzim)
    rw [hff, Complex.ofReal_mul_cpow (endScale_pos ha).le,
      cpow_mul_same_half_plane hq (Or.inl ⟨hw, hprod⟩), hqp, endScale_three_halves ha, haxis]
    simp only [endLeading, Bool.false_eq_true, ite_false] at *
    dsimp only [w]
    field_simp
    <;> ring
  · have hff : f z = (endScale a : ℂ) * ((-w) * q) := by
      rw [hform]
      dsimp [endMultiplier, w, q]
      push_cast
      ring
    have himf : (f z).im = endScale a * ((-w) * q).im := by
      rw [hff]
      simp
      <;> ring
    have hprod : ((-w) * q).im < 0 := by
      have hm : endScale a * ((-w) * q).im < 0 := by rw [← himf]; exact hside hzim
      by_contra hn
      have hp := mul_nonneg (endScale_pos ha).le (le_of_not_gt hn)
      linarith
    rw [hff, Complex.ofReal_mul_cpow (endScale_pos ha).le,
      cpow_mul_same_half_plane hq (Or.inr ⟨by simpa using neg_neg_of_pos hw, hprod⟩),
      hqp, neg_three_halves hw, endScale_three_halves ha, haxis]
    simp only [endLeading, ite_true] at *
    dsimp only [w]
    field_simp
    <;> ring

theorem real_axis_coordinate {h : ℂ → ℂ} {e a : ℝ} (right : Bool)
    (hh : AnalyticAt ℂ h (e : ℂ)) (ha : 0 < a) (haxis : h e = endLeading right a)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), h (star z) / h e = star (h z / h e)) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f e ∧ f e = 0 ∧ deriv f e ≠ 0 ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im →
        (if right then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = (z - e) ^ (3 / 2 : ℂ) * h z := by
  obtain ⟨f, hf, hfe, hdf, _, hside⟩ := real_axis_coordinate_reflection right hh ha haxis hstar
  exact ⟨f, hf, hfe, hdf, hside⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
