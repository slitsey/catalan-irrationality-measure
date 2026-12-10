module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Opening
public import CatalanCore.Uniform.Decay.Machine.Lowner.OpenedPointwise
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourceGasIntegral
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Filter CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped ENNReal BigOperators

private theorem arcTerm_nonnegative (D : ClassDRationalDesign) (γ : ℝ → ℂ)
    (n r : ℕ) {k : ℕ} (s t : Fin k → ℕ) (q : Fin k → ArcLabel D) :
    0 ≤ arcTerm D γ n r s t q := by
  unfold arcTerm
  positivity

theorem opened_minor_integral_eventually (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (U : OrientedArc (pt 0) 1) (hΓ : AllowedContour D pt (reflectedContour U.γ))
    (ρ : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ p : ℕ,∀ᶠ n : ℕ in atTop,∀ P : ClassDPhysicalPaths D,
      P.crossing=(n : ℝ)*pt 0 → ∀ i : D.familyOf.ι,D.familyOf.Adm i →
      ∀ hs : D.toClassDDesign.nativeScale i=n, ∀ T : Finset i.2,∀ h : ℂ,
      ‖h‖≤Real.exp (-ρ*(n : ℝ)) →
      ENNReal.ofReal (‖h‖^(D.toClassDDesign.probeNodes i T).card*minorArcIntegral D U.γ n P i T) ≤
        ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2)*Real.exp (-(n : ℝ)^2*(frozen D).energy pt))*
          ∫⁻ u : Fin (T.card+(D.geometry i.1).k) → Site,
            polynomialGasTerm D pt ρ n p (memberProbeSites D i T n hs) u
              ∂Measure.pi (fun _ => configMeasure P i.1 U.γ (pt 0) n) := by
  classical
  obtain ⟨p,hpoint⟩ := opened_arcTerm_eventually D pt U.γ hΓ ρ hε
  refine ⟨p,?_⟩
  filter_upwards [hpoint,eventually_gt_atTop 0] with n hpn hn P hP i hi hs T h hh
  let S := D.toClassDDesign.probeNodes i T
  let k := T.card+(D.geometry i.1).k
  let C := Real.exp (ε*(n : ℝ)^2)*Real.exp (-(n : ℝ)^2*(frozen D).energy pt)
  have hC : 0≤C := by dsimp [C]; positivity
  have hnodes := minorNodes_spec D i T
  have hS : S⊆D.toClassDDesign.common i := by
    dsimp [S]
    rw [D.toClassDDesign.probeNodes_eq_sdiff]
    exact Finset.sdiff_subset
  have hInt := arcTerm_integrable D U P hn hP i.1 (minorRows D i T) (minorCols D i T)
  have hnn : ∀ q,0≤arcTerm D U.γ n i.1 (minorRows D i T) (minorCols D i T) q :=
    arcTerm_nonnegative D U.γ n i.1 _ _
  have hfac : (1/(k.factorial : ℝ))≤1 := by
    apply (div_le_one (by positivity : (0 : ℝ)<k.factorial)).mpr
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hdrop : ‖h‖^S.card*minorArcIntegral D U.γ n P i T ≤
      ‖h‖^S.card*∫ q,arcTerm D U.γ n i.1 (minorRows D i T) (minorCols D i T) q
        ∂Measure.pi (fun _ => groupedSourceMeasure D P i.1) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_right hfac (integral_nonneg hnn)).trans_eq (one_mul _)
  apply (ENNReal.ofReal_le_ofReal hdrop).trans
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    (hInt.const_mul (‖h‖^S.card)) (Filter.Eventually.of_forall (fun q => mul_nonneg (by positivity) (hnn q)))]
  rw [← source_polynomialGas_integral D pt U.γ hΓ ρ P i T hn hs hP p,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [source_ae_arcActive P (pt 0) n i.1 k hP] with q hq
  have hb := hpn i hi hs S hS k (minorRows D i T) (minorCols D i T)
    hnodes.1 hnodes.2.1 hnodes.2.2.1 hnodes.2.2.2.1 q hq h hh
  have ha : 0≤∏ j,arcDensity D U.γ n (q j) :=
    Finset.prod_nonneg (fun j _ => arcDensity_nonneg D U.γ n (q j))
  have hp : 0≤∏ j,(1+‖scaledConfig D U.γ (pt 0) n (q j)‖)^p := by positivity
  have hb' := ENNReal.ofReal_le_ofReal hb
  rw [ENNReal.ofReal_mul' hp,ENNReal.ofReal_mul' ha,ENNReal.ofReal_mul hC,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => arcDensity_nonneg D U.γ n (q j)),
    ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)] at hb'
  exact hb'.trans_eq (by dsimp [C,S]; ac_rfl)

#print axioms opened_minor_integral_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner
