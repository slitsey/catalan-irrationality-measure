module
public import CatalanCore.Uniform.Decay.Machine.Contour
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory
open scoped ENNReal

theorem path_tame_of_sigmaCompact (p : ContourPath) (hJ : MeasurableSet p.J)
    (hσ : IsSigmaCompact p.J) (hc : ContinuousOn p.γ p.J) : p.Tame := by
  refine ⟨hJ, hc.aemeasurable hJ, ?_⟩
  obtain ⟨K, hK, hU⟩ := hσ.image_of_continuousOn (hc.prodMk continuousOn_const : ContinuousOn p.site p.J)
  change MeasurableSet (p.site '' p.J)
  have hU' : (⋃ n, K n) = p.site '' p.J := hU
  rw [← hU']
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

theorem path_tame_Ioi (p : ContourPath) {a : ℝ} (hJ : p.J = Ioi a)
    (hc : ContinuousOn p.γ p.J) : p.Tame := by
  apply path_tame_of_sigmaCompact p (hJ ▸ measurableSet_Ioi) ?_ hc
  rw [hJ, isSigmaCompact_iff_sigmaCompactSpace]
  haveI := (isOpen_Ioi (a := a)).locallyCompactSpace
  infer_instance

/-- Exact conversion of a nonnegative integrand to the path's arc-length measure. -/
theorem path_lintegral (p : ContourPath) (hp : p.Tame) (F : (ℂ × ℕ × ℕ) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x, F x ∂p.measure) =
      ∫⁻ t in p.J, ENNReal.ofReal ‖deriv p.γ t‖ * F (p.site t) := by
  have hs : AEMeasurable p.site (volume.restrict p.J) := hp.2.1.prodMk aemeasurable_const
  have hd : AEMeasurable (fun t => ENNReal.ofReal ‖deriv p.γ t‖) (volume.restrict p.J) :=
    ((measurable_deriv p.γ).norm.ennreal_ofReal).aemeasurable
  unfold ContourPath.measure
  rw [if_pos hp, lintegral_map' hF.aemeasurable
    (hs.mono_ac (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul₀ hd (hF.comp_aemeasurable hs)

end CatalanCore.Uniform.Decay.Machine.Lowner


