module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointMixture
public import CatalanCore.Uniform.Decay.Machine.Lowner.AssemblyBounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.DensityIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.RegularMeasureProperties
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Filter CatalanCore.Uniform.Decay.Class
open scoped ENNReal BigOperators

theorem source_gas_endpoint_eventually (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (γ : ℝ → ℂ) (hΓ : AllowedContour D pt (reflectedContour γ)) (ρ : ℝ) (K p : ℕ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (P : ClassDPhysicalPaths D),P.crossing=(n : ℝ)*pt 0 →
      ∀ r : ℕ,D.stride*r=n → ∀ k : ℕ,∀ S : Finset Site,k+S.card≤K*n →
      (∫⁻ u : Fin k → Site,polynomialGasTerm D pt ρ n p S u
        ∂Measure.pi (fun _ => configMeasure P r γ (pt 0) n)) ≤
      ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2))*
        ∫⁻ u : Fin k → Site,barePolynomialGasTerm D pt ρ n p S u
          ∂Measure.pi (fun _ => regularGasMeasure D pt γ ρ n r (pt 0)) := by
  classical
  obtain ⟨R,hR,hbound⟩ := allHelperSites_bounded D (pt 0) hΓ.1
  filter_upwards [endpoint_mixture_le_eventually D pt (reflectedContour γ) hΓ ρ K p
    (roundingBound D) hR hε,eventually_gt_atTop 0] with n hep hn P hP r hs k S hk
  haveI : SigmaFinite (reflectedContour γ).measure := allowed_measure_sigmaFinite D pt _ hΓ
  haveI : SigmaFinite (configMeasure P r γ (pt 0) n) := by unfold configMeasure; infer_instance
  haveI : SigmaFinite (regularGasMeasure D pt γ ρ n r (pt 0)) :=
    regularGasMeasure_sigmaFinite D pt γ hΓ ρ (pt 0) hn r
  rw [polynomialGasTerm_lintegral_density D pt ρ n p k S,
    weighted_config_decomposition D pt γ hΓ ρ hn P r (pt 0) hP]
  have hb := hep (regularGasMeasure D pt γ ρ n r (pt 0))
    (weighted_contour_le_regularGasMeasure D pt γ ρ n r (pt 0)) k S (atomDensity D pt ρ n)
    (fun a => (Real.exp_pos _).le) hk (badHelperSites D r (pt 0) n)
    (badHelperSites_card D r (pt 0) n) (by
      intro a ha
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
      apply hbound n r hn hs
      exact Finset.mem_image.mpr ⟨q,(Finset.mem_filter.mp hq).1,rfl⟩)
  exact hb

#print axioms source_gas_endpoint_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner
