module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ArcMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
public import Mathlib.Analysis.Calculus.Deriv.Star
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory
open scoped ENNReal

theorem reflectedContour_lintegral {γ : ℝ → ℂ}
    (hγ : LocallyLipschitzOn (Ici 0) γ) (F : Site → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂(reflectedContour γ).measure) =
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ‖deriv γ t‖ * F (γ t, 0, 0)) +
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ‖deriv γ t‖ * F (star (γ t), 0, 0) := by
  let p : ContourPath := { γ := γ, J := Ioi 0, bank := 0 }
  let q : ContourPath := { γ := fun t => star (γ t), J := Ioi 0, bank := 0 }
  have hc : ContinuousOn γ (Ioi (0 : ℝ)) := hγ.continuousOn.mono Ioi_subset_Ici_self
  have hp : p.Tame := path_tame_Ioi p rfl hc
  have hq : q.Tame := path_tame_Ioi q rfl hc.star
  have hm : (reflectedContour γ).measure = p.measure + q.measure := by
    simp [reflectedContour, Contour.measure, p, q]
  rw [hm, lintegral_add_measure, path_lintegral p hp F hF, path_lintegral q hq F hF]
  simp only [p, q, ContourPath.site, deriv.star', norm_star]

end CatalanCore.Uniform.Decay.Machine.Lowner
