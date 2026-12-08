module
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourceMeasurable
public import CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMapPi
public import CatalanCore.Uniform.Decay.Machine.Lowner.AllowedMeasure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class ClassDPhysicalPaths
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped ENNReal BigOperators

noncomputable def configMeasure {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (γ : ℝ → ℂ) (x : ℝ) (n : ℕ) : Measure Site :=
  (reflectedContour γ).measure + ∑ q ∈ groupedResidueLabels D r P.crossing,
    Measure.dirac (configSite D γ x n (Sum.inr q))

theorem source_config_map {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (γ : ℝ → ℂ) (hγ : LocallyLipschitzOn (Ici 0) γ) (x : ℝ)
    {n : ℕ} (hn : 0<n) :
    Measure.map (configSite D γ x n) ((groupedSourceMeasure D P r).withDensity
      (fun q => ENNReal.ofReal (arcDensity D γ n q))) = configMeasure P r γ x n := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hcomp : AEMeasurable (fun q => F (configSite D γ x n q)) (groupedSourceMeasure D P r) := by
    simpa only [Function.comp_def] using
      hF.comp_aemeasurable (source_config_aemeasurable P r γ hγ x hn)
  rw [lintegral_map' hF.aemeasurable
    ((source_config_aemeasurable P r γ hγ x hn).mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀
      (arcDensity_measurable D γ n).ennreal_ofReal.aemeasurable
      hcomp]
  simp only [Pi.mul_apply]
  rw [
    source_config_lintegral P r γ hγ x hn F hF]
  simp only [configMeasure, lintegral_add_measure, lintegral_finsetSum_measure,
    lintegral_dirac]

theorem source_config_pi_lintegral {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (γ : ℝ → ℂ) (hγ : LocallyLipschitzOn (Ici 0) γ) (x : ℝ)
    [SigmaFinite (reflectedContour γ).measure] {n : ℕ} (hn : 0<n)
    {I : Type*} [Fintype I] (F : (I → Site) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q : I → ArcLabel D, (∏ j, ENNReal.ofReal (arcDensity D γ n (q j)))*
      F (fun j => configSite D γ x n (q j)) ∂Measure.pi (fun _ => groupedSourceMeasure D P r)) =
    ∫⁻ z : I → Site, F z ∂Measure.pi (fun _ => configMeasure P r γ x n) := by
  haveI : SigmaFinite (configMeasure P r γ x n) := by unfold configMeasure; infer_instance
  exact weighted_map_pi_lintegral (groupedSourceMeasure D P r) (configMeasure P r γ x n)
    (configSite D γ x n) (source_config_aemeasurable P r γ hγ x hn)
    (fun q => ENNReal.ofReal (arcDensity D γ n q))
    (arcDensity_measurable D γ n).ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
    (source_config_map P r γ hγ x hn) F hF

#print axioms source_config_pi_lintegral
end CatalanCore.Uniform.Decay.Machine.Lowner



