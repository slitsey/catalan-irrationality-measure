module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperProof
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.LowerProof
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BandLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GapLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorLocal
@[expose] public section
set_option autoImplicit false
open Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem real_contour_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (x : ℝ) (hxmark : (x : ℂ) ∉ marked C) :
    ∃ U : Set ℂ, (x : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  have hne : (x : ℂ) ∉ LimitZero.endSet C.toEnds := fun h => hxmark (endSet_subset_marked C h)
  obtain ⟨I,hx⟩ := LimitZero.exists_interval_of_not_mem_endSet C.toEnds x hne
  fin_cases I
  · exact real_exterior_chart hP C hδ D hD (Or.inl rfl) x hx hxmark
  · exact real_band_chart hP C D hD (Or.inl rfl) x hx hxmark
  · exact real_saturated_chart hP C D hD x hx hxmark
  · exact real_free_gap_chart hP C D hD (Or.inl rfl) x hx hxmark
  · exact real_band_chart hP C D hD (Or.inr (Or.inl rfl)) x hx hxmark
  · exact real_free_gap_chart hP C D hD (Or.inr rfl) x hx hxmark
  · exact real_exterior_chart hP C hδ D hD (Or.inr (Or.inl rfl)) x hx hxmark
  · exact real_band_chart hP C D hD (Or.inr (Or.inr rfl)) x hx hxmark
  · exact real_exterior_chart hP C hδ D hD (Or.inr (Or.inr rfl)) x hx hxmark

theorem contour_chart_proof {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (z : ℂ) (hz : z ∉ marked C) :
    ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Local P C δ D U) := by
  by_cases him : z.im = 0
  · have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
    obtain ⟨U,hzU,hA⟩ := real_contour_chart hP C hδ D hD z.re (by simpa only [he] using hz)
    exact ⟨U,by simpa only [he] using hzU,hA⟩
  · rcases lt_or_gt_of_ne him with hn | hp
    · exact lower_contour_chart hP C hδ D hD z hn
    · exact upper_contour_chart hP C hδ D hD z hp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
