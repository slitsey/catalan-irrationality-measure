module
public import CatalanCore.Uniform.Decay.Machine.Lowner.BareGas
public import CatalanCore.Carried.PiWithDensity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Uniform.Decay.Class
open scoped ENNReal BigOperators

theorem polynomialGasTerm_lintegral_density (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (ρ : ℝ) (n p k : ℕ) (S : Finset Site) (μ : Measure Site) [SigmaFinite μ] :
    (∫⁻ u : Fin k → Site,polynomialGasTerm D pt ρ n p S u ∂Measure.pi (fun _ => μ)) =
    ∫⁻ u : Fin k → Site,barePolynomialGasTerm D pt ρ n p S u
      ∂Measure.pi (fun _ => μ.withDensity (fun s => ENNReal.ofReal (mixedDensity D pt ρ n s))) := by
  have hd := (mixedDensity_measurable D pt ρ n).ennreal_ofReal
  rw [CatalanCore.Carried.Pi.pi_withDensity (fun _ : Fin k => μ) (fun _ => hd)]
  have hdp : Measurable (fun u : Fin k → Site => ∏ j,ENNReal.ofReal (mixedDensity D pt ρ n (u j))) := by
    exact Finset.measurable_prod _ (fun j _ => hd.comp (measurable_pi_apply j))
  rw [lintegral_withDensity_eq_lintegral_mul₀ hdp.aemeasurable
    (barePolynomialGasTerm_measurable D pt ρ n p k S).aemeasurable]
  exact lintegral_congr (polynomialGasTerm_density_factor D pt ρ n p S)

#print axioms polynomialGasTerm_lintegral_density
end CatalanCore.Uniform.Decay.Machine.Lowner
