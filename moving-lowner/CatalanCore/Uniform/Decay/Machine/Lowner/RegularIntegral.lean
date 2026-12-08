module
public import CatalanCore.Uniform.Decay.Machine.Lowner.RegularMeasureProperties
public import CatalanCore.Uniform.Decay.Machine.Lowner.DensityIntegral
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Uniform.Decay.Class
open scoped ENNReal BigOperators

theorem unitGasTerm_density_lintegral (μ : Measure Site) [SigmaFinite μ]
    (v w : Site → ℝ) (hv : Measurable v) (hv0 : ∀ s,0≤v s) (S : Finset Site) (k : ℕ)
    (F : (Fin k → Site) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst (fun _ => 1) w S u)*F u
      ∂Measure.pi (fun _ => μ.withDensity (fun s => ENNReal.ofReal (v s)))) =
    ∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst v w S u)*F u
      ∂Measure.pi (fun _ => μ) := by
  classical
  have hd := hv.ennreal_ofReal
  have hg : Measurable (fun u : Fin k → Site =>
      ENNReal.ofReal (unitGasTerm Prod.fst (fun _ => 1) w S u)*F u) :=
    (measurable_unitGasTerm Prod.fst _ w measurable_fst measurable_const S).ennreal_ofReal.mul hF
  rw [CatalanCore.Carried.Pi.pi_withDensity (fun _ : Fin k => μ) (fun _ => hd)]
  have hdp : Measurable (fun u : Fin k → Site => ∏ j,ENNReal.ofReal (v (u j))) := by
    exact Finset.measurable_prod _ (fun j _ => hd.comp (measurable_pi_apply j))
  rw [lintegral_withDensity_eq_lintegral_mul₀ hdp.aemeasurable hg.aemeasurable]
  apply lintegral_congr
  intro u
  have he : unitGasTerm Prod.fst v w S u =
      (∏ j,v (u j))*unitGasTerm Prod.fst (fun _ => 1) w S u := by
    unfold unitGasTerm
    simp only [Finset.prod_const_one,mul_one]
    ac_rfl
  rw [he,ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ => hv0 (u j))),
    ENNReal.ofReal_prod_of_nonneg (fun j _ => hv0 (u j))]
  simp only [Pi.mul_apply]
  ac_rfl

theorem regular_bare_integral (D : ClassDRationalDesign) (pt : ℕ → ℝ) (γ : ℝ → ℂ)
    (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ x : ℝ) {n : ℕ} (hn : 0<n)
    (r p k : ℕ) (S : Finset Site) :
    (∫⁻ u : Fin k → Site,barePolynomialGasTerm D pt ρ n p S u
      ∂Measure.pi (fun _ => regularGasMeasure D pt γ ρ n r x)) =
    ∫⁻ u : Fin k → Site,
      ENNReal.ofReal (unitGasTerm Prod.fst (continuumDensity D pt n) (atomDensity D pt ρ n) S u)*
        ∏ j,ENNReal.ofReal ((1+‖(u j).1‖)^p)
      ∂Measure.pi (fun _ => (reflectedContour γ).measure+
        ∑ a∈interiorHelperSites D r x n,Measure.dirac a) := by
  classical
  haveI : SigmaFinite (reflectedContour γ).measure := allowed_measure_sigmaFinite D pt _ hΓ
  haveI : SigmaFinite (∑ a∈interiorHelperSites D r x n,Measure.dirac a) := by
    rw [← Finset.sum_coe_sort,← Measure.sum_fintype]
    infer_instance
  rw [regularGasMeasure_eq_density D pt γ ρ x hn r]
  unfold barePolynomialGasTerm
  apply unitGasTerm_density_lintegral _ _ _ (continuumDensity_measurable D pt n)
    (fun s => (Real.exp_pos _).le)
  exact Finset.measurable_prod _ (fun j _ =>
    ((measurable_const.add (measurable_fst.comp (measurable_pi_apply j)).norm).pow_const p).ennreal_ofReal)

theorem unitGasTerm_atom_congr (v w w' : Site → ℝ) (S : Finset Site)
    (h : ∀ s∈S,w s=w' s) {k : ℕ} (u : Fin k → Site) :
    unitGasTerm Prod.fst v w S u=unitGasTerm Prod.fst v w' S u := by
  unfold unitGasTerm
  rw [Finset.prod_congr rfl h]

#print axioms regular_bare_integral
end CatalanCore.Uniform.Decay.Machine.Lowner
