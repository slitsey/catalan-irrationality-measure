module
public import CatalanCore.Uniform.Decay.Machine.Lowner.OpenedIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointAssembly
public import CatalanCore.Uniform.Decay.Machine.Lowner.RegularPartition
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Filter CatalanCore.Uniform.Decay.Class
open scoped ENNReal BigOperators

theorem minor_le_gas_eventually (D : ClassDRationalDesign) (x : ℝ) (U : OrientedArc x 1)
    (hΓ : AllowedContour D (resolve D x) (reflectedContour U.γ)) (ρ : ℝ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ P : ClassDPhysicalPaths D,P.crossing=(n : ℝ)*x →
      ∀ i : D.familyOf.ι,D.familyOf.Adm i → D.toClassDDesign.nativeScale i=n →
      ∀ T : Finset i.2,∀ h : ℂ,‖h‖≤Real.exp (-ρ*(n : ℝ)) →
      ‖h‖^(D.toClassDDesign.probeNodes i T).card*minorArcIntegral D U.γ n P i T ≤
        Real.exp (ε*(n : ℝ)^2)*
          (((interiorHelperSites D i.1 x n).card+1 : ℕ) : ℝ)^(T.card+(D.geometry i.1).k)*
          (ep D).Z (resolve D x) (fun _ => reflectedContour U.γ) (N D (mode D i)) 1 n ρ := by
  classical
  have hε3 : 0<ε/3 := by linarith
  obtain ⟨K,hK⟩ := opened_count_linear D
  obtain ⟨p,hopen⟩ := opened_minor_integral_eventually D (resolve D x) U hΓ ρ hε3
  filter_upwards [hopen,source_gas_endpoint_eventually D (resolve D x) U.γ hΓ ρ K p hε3,
    regular_gas_le_Z_eventually D x U.γ hΓ ρ K p hε3,eventually_gt_atTop 0]
    with n ho he hr hn P hP i hi hs T h hh
  let S := memberProbeSites D i T n hs
  let k := T.card+(D.geometry i.1).k
  let e := ENNReal.ofReal (Real.exp (ε/3*(n : ℝ)^2))
  let E := ENNReal.ofReal (Real.exp (-(n : ℝ)^2*(frozen D).energy (resolve D x)))
  let a := (((interiorHelperSites D i.1 x n).card+1 : ℕ) : ℝ≥0∞)^k
  let Z := ENNReal.ofReal ((ep D).Z (resolve D x) (fun _ => reflectedContour U.γ) (N D (mode D i)) 1 n ρ)
  have hk : k+S.card≤K*n := by
    dsimp [k,S]
    rw [memberProbeSites_card D i T hn hs]
    exact hK n hn i hs T
  have ho' := ho P (by simpa only [resolve_crossing] using hP) i hi hs T h hh
  have he' := he P (by simpa only [resolve_crossing] using hP) i.1 hs k S hk
  simp only [resolve_crossing] at ho' he'
  have hr' := hr i hi hs T hk
  have hstep := ho'.trans (mul_le_mul_of_nonneg_left he'
    (show (0 : ℝ≥0∞)≤ENNReal.ofReal (Real.exp (ε/3*(n : ℝ)^2)*
      Real.exp (-(n : ℝ)^2*(frozen D).energy (resolve D x))) from bot_le))
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hstep
  have hstep' : ENNReal.ofReal (‖h‖^(D.toClassDDesign.probeNodes i T).card*
      minorArcIntegral D U.γ n P i T) ≤ e*e*(E*
        ∫⁻ u : Fin k → Site,barePolynomialGasTerm D (resolve D x) ρ n p S u
          ∂Measure.pi (fun _ => regularGasMeasure D (resolve D x) U.γ ρ n i.1 x)) := by
    convert hstep using 1 <;> dsimp [e,E] <;> ac_rfl
  have hfinal := hstep'.trans (mul_le_mul_of_nonneg_left hr' (show (0 : ℝ≥0∞)≤e*e from bot_le))
  have heq : e*e*e=ENNReal.ofReal (Real.exp (ε*(n : ℝ)^2)) := by
    dsimp [e]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    congr 1
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hz0 := epZ_nonnegative D (resolve D x) (reflectedContour U.γ) ρ (mode D i) n
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  convert hfinal using 1
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  change _ = e*e*(e*a*Z)
  rw [← heq]
  dsimp [a,Z,k]
  ac_rfl

#print axioms minor_le_gas_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner
