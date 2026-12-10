module
public import CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMixedPartition.Atoms
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas
open WeightedMixedPartition FarFactor
open scoped ENNReal BigOperators Classical

/-- Polynomial factors on contour variables and bounded added atoms have zero
quadratic cost before the exact ordinary mixed-gas partition comparison. -/
theorem weighted_mixed_partition_eventually (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) (K p : ℕ) {R : ℝ} (hR : 0≤R)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, 0<n ∧
      let v : Site → ℝ := fun s=>Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)
      ∀ (k : ℕ) (w : Site → ℝ), (∀ a,0≤w a) →
      ∀ Λ A S : Finset Site,A⊆Λ → S⊆Λ → (∀ a∈A,v a=w a) →
      (∀ a∈A,‖a.1‖≤R) → k+S.card≤K*n →
      (∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst v w S u)*
        (∏ j,ENNReal.ofReal ((1+‖(u j).1‖)^p))
          ∂Measure.pi (fun _=>Γ.measure+∑ a∈A,Measure.dirac a)) ≤
        ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*((A.card+1:ℕ):ℝ≥0∞)^k*
          ENNReal.ofReal (partitionZ (κ:=Unit) (P:=Unit) (X:=fun _=>Site)
            (fun _=>Γ.measure) (fun _ _=>Prod.fst) (fun _ _=>1)
            (fun _=>v) (fun _=>w) (fun _=>k+S.card) (fun _=>Λ)) := by
  classical
  haveI := allowed_measure_sigmaFinite D pt Γ hΓ
  obtain ⟨A₀,hA₀,J,hJ,hpoly⟩ := contour_polynomial_cost D pt Γ hΓ K p
  let L : ℝ := (1+R)^p
  have hL : 0≤L := by dsimp [L];positivity
  have hbudget := factor_budget_eventually A₀ (J+L) K p hA₀ (add_nonneg hJ hL)
    (Nat.cast_nonneg _) hε
  filter_upwards [hpoly,hbudget,eventually_gt_atTop 0] with n hn hbn hn0
  refine ⟨hn0,?_⟩
  intro v k w hw Λ A S hA hS hva hnorm hk
  let μ : Measure Site := Γ.measure+∑ a∈A,Measure.dirac a
  haveI : SigmaFinite μ := by dsimp [μ];infer_instance
  let V := continuumField D pt
  have hV : Continuous V := continuumField_continuous D pt
  let B : ℝ := (1+A₀*(n:ℝ))^p+(J+L)
  have hB₀ : 0≤(1+A₀*(n:ℝ))^p+J := by
    have hAA : 0≤A₀ := by linarith
    positivity
  have hAA : 0≤A₀ := by linarith
  have hB : 0≤B := by dsimp [B];positivity
  have hpolyμ : ∀ P : Polynomial ℂ,P.natDegree≤K*n →
      (∫⁻ x,ENNReal.ofReal ((1+‖x.1‖)^p*polynomialField V n P x.1) ∂μ)≤
        ENNReal.ofReal B*∫⁻ x,ENNReal.ofReal (polynomialField V n P x.1) ∂μ := by
    intro P hP
    have hh := polynomial_add_atoms Γ.measure V hV n p ((1+A₀*(n:ℝ))^p+J) R
      hB₀ hR A hnorm P (hn P hP)
    simpa only [μ,B,add_assoc] using hh
  have hfactor := unitGasTerm_polynomial_factor μ Prod.fst measurable_fst V hV n K p B hB hpolyμ k w hw S hk
  have hkR : (k:ℝ)≤(K:ℝ)*n := by exact_mod_cast (show k≤K*n by omega)
  have hc : (ENNReal.ofReal B)^k≤ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2)) := by
    rw [← ENNReal.ofReal_pow hB]
    exact ENNReal.ofReal_le_ofReal (hbn k hkR)
  have hweighted :
      (∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst v w S u)*
        (∏ j,ENNReal.ofReal ((1+‖(u j).1‖)^p)) ∂Measure.pi (fun _=>μ))≤
        ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*
          ∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst v w S u) ∂Measure.pi (fun _=>μ) := by
    have hh := hfactor.trans (mul_le_mul hc le_rfl bot_le bot_le)
    simpa only [v,V,gasV_eq,continuumField] using hh
  have hvmeas : Measurable v := by
    dsimp [v]
    simp only [gasV_eq]
    change Measurable (fun s : Site=>Real.exp (-(n:ℝ)*continuumField D pt s.1))
    exact (Real.continuous_exp.comp (continuous_const.mul ((continuumField_continuous D pt).comp continuous_fst))).measurable
  have hm := lintegral_unitGasTerm_mixed_le Γ.measure 1 le_rfl ENNReal.one_ne_top Prod.fst v w
    measurable_fst hvmeas (fun a=>(Real.exp_pos _).le) hw Λ A S hA hS hva
    (fun T hT=>unitGasTerm_integrable D pt Γ hΓ n hn0 (k+S.card-T.card) T w)
  simp only [one_smul,one_pow,mul_one,one_mul] at hm
  exact hweighted.trans (by simpa only [μ,mul_assoc] using mul_le_mul (le_refl (ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2)))) hm bot_le bot_le)

#print axioms weighted_mixed_partition_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner

