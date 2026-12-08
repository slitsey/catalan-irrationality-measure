module
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasLink
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped ENNReal BigOperators

theorem source_polynomialGas_integral (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ)
    (P : ClassDPhysicalPaths D) (i : D.familyOf.ι) (T : Finset i.2) {n k : ℕ} (hn : 0<n)
    (hs : D.toClassDDesign.nativeScale i=n) (hP : P.crossing=(n : ℝ)*pt 0) (p : ℕ) :
    (∫⁻ q : Fin k → ArcLabel D,
      ENNReal.ofReal (configurationGasIntegrand D pt γ ρ n (D.toClassDDesign.probeNodes i T) q)*
        (∏ j,ENNReal.ofReal (arcDensity D γ n (q j)))*
        ∏ j,ENNReal.ofReal ((1+‖scaledConfig D γ (pt 0) n (q j)‖)^p)
          ∂Measure.pi (fun _ => groupedSourceMeasure D P i.1)) =
    ∫⁻ u : Fin k → Site, polynomialGasTerm D pt ρ n p (memberProbeSites D i T n hs) u
      ∂Measure.pi (fun _ => configMeasure P i.1 γ (pt 0) n) := by
  haveI := allowed_measure_sigmaFinite D pt (reflectedContour γ) hΓ
  rw [← source_config_pi_lintegral P i.1 γ (allowed_path_data hΓ).1 (pt 0) hn
    (polynomialGasTerm D pt ρ n p (memberProbeSites D i T n hs))
    (polynomialGasTerm_measurable D pt ρ n p k _)]
  apply lintegral_congr_ae
  filter_upwards [source_ae_arcActive P (pt 0) n i.1 k hP] with q hq
  rw [configurationGasIntegrand_eq_unitGasTerm D pt γ hΓ ρ i T hn hs q hq]
  simp only [polynomialGasTerm,Function.comp_def,configSite]
  ac_rfl

#print axioms source_polynomialGas_integral
end CatalanCore.Uniform.Decay.Machine.Lowner
