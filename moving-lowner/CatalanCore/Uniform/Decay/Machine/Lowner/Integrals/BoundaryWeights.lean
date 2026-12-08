module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoverMoments
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Charges

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Filter Topology Polynomial CoverAux Band

/-- The endpoint factor removes a logarithmic phase singularity, including at
charges. This is proved from the actual Cover exponential. -/
theorem charged_weighted_phase_limit (d : Data) (h : d.Admissible) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w)
    {j : ℝ} (hj : j≠0) (hr : ∀r∈d.roots,d.realProjection j≠r) :
    Tendsto (fun w=>(d.z w-d.z (j : ℂ))*Θ w) (𝓝[upper] (j : ℂ)) (𝓝 0) := by
  let J := d.realProjection j
  let F : ℂ→ℂ := fun w=>(CoverAux.eval d.N (d.z w)+d.yExtension J w)^2/CoverAux.eval d.E (d.z w)
  have hn : AnalyticAt ℂ (fun w=>CoverAux.eval d.N (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hE : AnalyticAt ℂ (fun w=>CoverAux.eval d.E (d.z w)) (j : ℂ) :=
    ((Polynomial.differentiable (d.E.map (algebraMap ℝ ℂ))).analyticAt (d.z (j : ℂ))).comp
      (projection_analytic_real d hj)
  have hF : MeromorphicAt F (j : ℂ) :=
    ((hn.add (yExtension_analytic_real d hj hr)).pow 2).meromorphicAt.div hE.meromorphicAt
  have heF : ∀ᶠw in 𝓝[upper] (j : ℂ),Complex.exp (2*Θ w)=F w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have he2 : Complex.exp (2*Θ w)=Complex.exp (Θ w)^2 := by
      simpa only [Nat.cast_ofNat] using Complex.exp_natCast_mul 2 (Θ w)
    rw [he2,hexp w hw,←d.phaseExpExtension_eq h.η_pos J hw]
    change ((CoverAux.eval d.N (d.z w)+d.yExtension J w)/d.piExtension J (d.z w))^2=_
    rw [div_pow,piExtension_square]
  obtain ⟨k,K,hK,heK⟩ := meromorphic_phase_logarithmic j hΘ hF heF
  have hz := (projection_analytic_real d hj).continuousAt
  have hc : ContinuousAt (fun w=>((k : ℂ)/2)*logProjectionPrimitive d j w+
      (d.z w-d.z (j : ℂ))*K w/2) (j : ℂ) :=
    (continuousAt_const.mul (logProjectionPrimitive_continuousAt d hj)).add
      (((hz.sub continuousAt_const).mul hK.continuousAt).div_const 2)
  have hl : Tendsto (fun w=>((k : ℂ)/2)*logProjectionPrimitive d j w+
      (d.z w-d.z (j : ℂ))*K w/2) (𝓝[upper] (j : ℂ)) (𝓝 0) := by
    simpa [logProjectionPrimitive] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply hl.congr'
  filter_upwards [heK] with w hw
  dsimp only [logProjectionPrimitive]
  linear_combination -(d.z w-d.z (j : ℂ))*hw/2

 theorem weighted_phase_limit (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0) :
    Tendsto (fun w=>(d.z w-d.z (j : ℂ))*Θ w) (𝓝[upper] (j : ℂ)) (𝓝 0) := by
  by_cases hr : ∀r∈d.roots,d.realProjection j≠r
  · exact charged_weighted_phase_limit d h hΘ hexp hj hr
  · push_neg at hr
    obtain ⟨r,hr,heq⟩ := hr
    have huc := hu r hr
    obtain ⟨θ,hθ,heθ,_⟩ := continuous_phase_extension d h hΘ.continuousOn hexp hj
      (by simpa only [heq] using huc.1) (by simpa only [heq] using huc.2.1)
      (by simpa only [heq] using huc.2.2)
    have hc : Tendsto (fun w=>(d.z w-d.z (j : ℂ))*θ w) (𝓝 (j : ℂ)) (𝓝 0) := by
      simpa only [Pi.mul_apply,Pi.sub_apply,sub_self,zero_mul] using (((projection_analytic_real d hj).continuousAt.fun_sub (continuousAt_const (y := d.z (j : ℂ)))).fun_mul hθ).tendsto
    have hl : Tendsto (fun w=>(d.z w-d.z (j : ℂ))*θ w) (𝓝[upper] (j : ℂ)) (𝓝 0) := by
      simpa using hc.mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [heθ] with w hw
    rw [hw]

 theorem coverSecond_boundary_limit (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0) :
    ∃v : ℂ,Tendsto (coverSecond d Θ) (𝓝[upper] (j : ℂ)) (𝓝 v) := by
  have hW : DifferentiableOn ℂ (d.potential Θ) upper :=
    fun w hw=>(d.potential_hasDerivAt hΘ hw).differentiableAt.differentiableWithinAt
  obtain ⟨v,hv⟩ := all_finite_boundary_limits d h hu hΘ hW hexp
    (fun w hw=>(d.potential_hasDerivAt hΘ hw).deriv) j hj
  have hz : Tendsto (zPrime d.η) (𝓝[upper] (j : ℂ)) (𝓝 (zPrime d.η (j : ℂ))) :=
    (zPrime_analytic_real d.η hj).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hl := (hv.mul hz).norm
  have hb := hl.eventually (gt_mem_nhds (show ‖v*zPrime d.η (j : ℂ)‖<‖v*zPrime d.η (j : ℂ)‖+1 by linarith))
  apply primitive_limit_of_bounded_deriv j
    (fun w hw=>(coverSecond_hasDerivAt d hΘ hw).differentiableAt.differentiableWithinAt)
    (show 0≤‖v*zPrime d.η (j : ℂ)‖+1 by positivity)
  filter_upwards [hb,self_mem_nhdsWithin] with w hw hwu
  rw [(coverSecond_hasDerivAt d hΘ hwu).deriv]
  exact hw.le

#print axioms weighted_phase_limit
#print axioms coverSecond_boundary_limit
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
