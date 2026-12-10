module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.ParameterDensity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.BasePhaseGerm
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealAnalyticGlue
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

 theorem rawPhase_base_real_germ (d : Data) (hd : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hexp : ∀ w∈upper, Complex.exp (Θ w)=d.phaseExp w)
    {x : ℝ} (hΔ : d.N.eval x^2-d.E.eval x<0) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (x : ℂ) ∧
      (fun r : ℝ => E (r : ℂ)) =ᶠ[𝓝 x] Band.rawPhase d Θ := by
  have hEpos : 0<d.E.eval x := by nlinarith [sq_nonneg (d.N.eval x)]
  obtain ⟨hp,h1,he⟩ := Band.positive_E_denominator_regular d hEpos
  have hr := Band.negative_discriminant_avoids_roots d hd hΔ
  have hx := Band.rawLift_projection d hd.η_pos x
  obtain ⟨θ,hθ,heθ⟩ := Band.regular_phase_extension d hd hΘ hexp
    (ne_of_gt (Band.rawLift_pos d hd.η_pos x))
    (by simpa only [hx] using hp) (by simpa only [hx] using h1)
    (by simpa only [hx] using he) (by simpa only [hx] using hr)
  let E : ℂ → ℂ := fun z => θ (rawBranch d.ξ d.η z)
  have hb : rawBranch d.ξ d.η (x : ℂ)=(Band.rawLift d x : ℂ) := by
    rw [rawBranch_real d.ξ hd.η_pos x,rawRealSheet_eq_coordinate]; rfl
  refine ⟨E,(by dsimp only [E]; apply AnalyticAt.comp _ (rawBranch_analyticAt_real d.ξ hd.η_pos x); rw [hb]; exact hθ),?_⟩
  have ht : Tendsto (Band.rawLift d) (𝓝 x) (𝓝 (Band.rawLift d x)) :=
    (Primitive.w_continuous d.ξ d.η).continuousAt.tendsto
  filter_upwards [ht.eventually (Band.boundaryTrace_eq_analytic_germ hθ heθ)] with r hr
  dsimp only [E,Band.rawPhase]
  rw [rawBranch_real d.ξ hd.η_pos r,rawRealSheet_eq_coordinate]
  exact hr.symm

 theorem bandDensity_interior_germ {d : Data}
    (c : Band.BandCertificate d) (hd : d.Admissible) (hu : Band.EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w∈upper, Complex.exp (Θ w)=d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv∈c.bands) (hab : iv.1 < iv.2) (A B : ℝ)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (t : ℂ) ∧
      (fun r : ℝ => E (r : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
        (fun r => (Band.rawDensity d Θ A B (realParameter iv.1 iv.2 (r : ℂ)).re : ℂ)) := by
  let γ := realParameter iv.1 iv.2
  let x := (γ (t : ℂ)).re
  have hx : x∈Ioo iv.1 iv.2 :=
    (realSmoothLeg_arc_real iv.1 iv.2 hab (show γ (t : ℂ)∈(realSmoothLeg iv.1 iv.2 hab).arc from ⟨t,ht,rfl⟩)).2
  obtain ⟨F,hF,heF⟩ := rawPhase_base_real_germ d hd hΘ hexp (c.negative_inside hd hiv hx)
  have hγ : AnalyticAt ℂ γ (t : ℂ) := by
    exact (show DifferentiableOn ℂ γ univ from fun z _ =>
      (realParameter_hasDerivAt iv.1 iv.2 z).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_univ _ (mem_univ _)
  have hγreal (r : ℝ) : γ (r : ℂ)=((γ (r : ℂ)).re : ℂ) := by
    dsimp [γ]; rw [realParameter_ofReal]; simp only [ofReal_re]
  have hE : AnalyticAt ℂ (fun z => F (γ z)) (t : ℂ) := by
    apply AnalyticAt.comp _ hγ
    rw [hγreal]; exact hF
  have he : (fun r : ℝ => F (γ (r : ℂ))) =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
      (fun r => Band.rawPhase d Θ (γ (r : ℂ)).re) := by
    have hc : Continuous (fun r : ℝ => (γ (r : ℂ)).re) := by dsimp [γ,realParameter]; fun_prop
    filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.tendsto.eventually heF)] with r hr
    rw [hγreal]; exact hr
  refine ⟨Band.affinePhaseDensity A B (fun z => F (γ z)),Band.affinePhaseDensity_analytic A B hE,?_⟩
  apply Band.affinePhaseDensity_parameter_germ d he
  intro r hr
  exact c.phase_real_closed hd hu hΘ.continuousOn hexp hiv hab _
    (realSmoothLeg_range_real iv.1 iv.2 hab (show γ (r : ℂ)∈(realSmoothLeg iv.1 iv.2 hab).range from ⟨r,hr,rfl⟩)).2

 theorem bandDensity_exists_analytic {d : Data} (c : Band.BandCertificate d)
    (hd : d.Admissible) (hu : Band.EndpointsUncharged d)
    {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ w∈upper, Complex.exp (Θ w)=d.phaseExp w)
    {iv : ℝ × ℝ} (hiv : iv∈c.bands) (hab : iv.1 < iv.2) (A B : ℝ) :
    ∃ U : Set ℂ, ∃ E : ℂ → ℂ, IsOpen U ∧ (∀ t∈Icc (0 : ℝ) 1, (t : ℂ)∈U) ∧
      DifferentiableOn ℂ E U ∧ ∀ t∈Icc (0 : ℝ) 1,
        E (t : ℂ)=(Band.rawDensity d Θ A B (realParameter iv.1 iv.2 (t : ℂ)).re : ℂ) := by
  apply exists_analytic_interval_extension
  obtain ⟨L,R,hL,hR,_,_,heL,heR⟩ := c.realParameter_density_endpoint_germs hd hu hΘ.continuousOn hexp hiv hab A B
  intro t ht
  by_cases h0 : t=0
  · subst t; exact ⟨L,by simpa only [ofReal_zero] using hL,heL⟩
  by_cases h1 : t=1
  · subst t; exact ⟨R,by simpa only [ofReal_one] using hR,heR⟩
  exact bandDensity_interior_germ c hd hu hΘ hexp hiv hab A B
    ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.bandDensity_exists_analytic
