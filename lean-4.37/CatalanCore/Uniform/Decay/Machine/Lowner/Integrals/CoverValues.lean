module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.BoundaryWeights
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Filter Topology Polynomial CoverAux Band MeasureTheory

 theorem potential_tendsto_boundary (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0) :
    Tendsto (d.potential Θ) (𝓝[upper] (j : ℂ)) (𝓝 (boundaryTrace (d.potential Θ) j)) := by
  exact tendsto_extendFrom (all_finite_boundary_limits d h hu hΘ
    (fun w hw=>(d.potential_hasDerivAt hΘ hw).differentiableAt.differentiableWithinAt) hexp
    (fun w hw=>(d.potential_hasDerivAt hΘ hw).deriv) j hj)

 theorem second_tendsto_boundary (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0) :
    Tendsto (coverSecond d Θ) (𝓝[upper] (j : ℂ)) (𝓝 (boundaryTrace (coverSecond d Θ) j)) :=
  tendsto_extendFrom (coverSecond_boundary_limit d h hu hΘ hexp hj)

 theorem firstMoment_boundary_limit (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0) :
    Tendsto (firstMomentPrimitive d Θ (d.z (j : ℂ))) (𝓝[upper] (j : ℂ))
      (𝓝 (boundaryTrace (d.potential Θ) j)) := by
  have he : firstMomentPrimitive d Θ (d.z (j : ℂ))=
      fun w=>-((d.z w-d.z (j : ℂ))*Θ w)+d.potential Θ w := by
    funext w
    unfold firstMomentPrimitive
    ring
  rw [he]
  simpa using (weighted_phase_limit d h hu hΘ hexp hj).neg.add (potential_tendsto_boundary d h hu hΘ hexp hj)

 theorem secondMoment_boundary_limit (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0) :
    Tendsto (secondMomentPrimitive d Θ (d.z (j : ℂ))) (𝓝[upper] (j : ℂ))
      (𝓝 (boundaryTrace (coverSecond d Θ) j)) := by
  have hz : Tendsto (fun w=>d.z w-d.z (j : ℂ)) (𝓝[upper] (j : ℂ)) (𝓝 0) := by
    simpa using ((projection_analytic_real d hj).continuousAt.fun_sub (continuousAt_const (y := d.z (j : ℂ)))).tendsto.mono_left nhdsWithin_le_nhds
  have he : secondMomentPrimitive d Θ (d.z (j : ℂ))=
      fun w=>(d.z w-d.z (j : ℂ))*((d.z w-d.z (j : ℂ))*Θ w)/2-
        (d.z w-d.z (j : ℂ))*d.potential Θ w+coverSecond d Θ w := by
    funext w
    unfold secondMomentPrimitive
    ring
  rw [he]
  simpa using (((hz.mul (weighted_phase_limit d h hu hΘ hexp hj)).div_const 2).sub
    (hz.mul (potential_tendsto_boundary d h hu hΘ hexp hj))).add (second_tendsto_boundary d h hu hΘ hexp hj)

/-- Integration by parts on any upper-cover leg, with the boundary charge
singularity removed by the moment factor. No field identity is assumed. -/
theorem cover_firstMoment_value (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0)
    (δ v : ℝ→ℂ) (hδ : ∀t∈Ioo (0 : ℝ) 1,HasDerivAt δ (v t) t)
    (hup : ∀t∈Ioo (0 : ℝ) 1,δ t∈upper)
    (h0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 I))
    (h1 : Tendsto δ (𝓝[<] (1 : ℝ)) (𝓝[upper] (j : ℂ)))
    (hint : IntervalIntegrable (fun t=>(d.z (j : ℂ)-d.z (δ t))*deriv Θ (δ t)*v t) volume 0 1) :
    (∫t in Ioo (0 : ℝ) 1,(d.z (j : ℂ)-d.z (δ t))*deriv Θ (δ t)*v t)=boundaryTrace (d.potential Θ) j := by
  have hc : ContinuousAt (firstMomentPrimitive d Θ (d.z (j : ℂ))) I :=
    ((continuousAt_const.sub (hasDerivAt_projection d.ξ d.η I_mem_upper).continuousAt).mul
      (hΘ.differentiableAt (upper_open.mem_nhds I_mem_upper)).continuousAt).add
      (d.potential_hasDerivAt hΘ I_mem_upper).continuousAt
  have ht0 : Tendsto (fun t=>firstMomentPrimitive d Θ (d.z (j : ℂ)) (δ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,firstMomentPrimitive_tip d hΘ0] using hc.tendsto.comp h0
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0 : ℝ)<1)
    (fun t ht=>firstMomentPrimitive_comp_hasDerivAt d hΘ _ (hδ t ht) (hup t ht)) hint ht0
    ((firstMoment_boundary_limit d h hu hΘ hexp hj).comp h1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)≤1),integral_Ioc_eq_integral_Ioo] at he
  simpa using he

 theorem cover_secondMoment_value (d : Data) (h : d.Admissible) (hu : EndpointsUncharged d)
    {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) {j : ℝ} (hj : j≠0)
    (δ v : ℝ→ℂ) (hδ : ∀t∈Ioo (0 : ℝ) 1,HasDerivAt δ (v t) t)
    (hup : ∀t∈Ioo (0 : ℝ) 1,δ t∈upper)
    (h0 : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 I))
    (h1 : Tendsto δ (𝓝[<] (1 : ℝ)) (𝓝[upper] (j : ℂ)))
    (hint : IntervalIntegrable (fun t=>(d.z (j : ℂ)-d.z (δ t))^2*deriv Θ (δ t)*v t/2) volume 0 1) :
    (∫t in Ioo (0 : ℝ) 1,(d.z (j : ℂ)-d.z (δ t))^2*deriv Θ (δ t)*v t/2)=boundaryTrace (coverSecond d Θ) j := by
  have hc : ContinuousAt (secondMomentPrimitive d Θ (d.z (j : ℂ))) I := by
    have hz : ContinuousAt (fun w=>d.z (j : ℂ)-d.z w) I :=
      continuousAt_const.sub (hasDerivAt_projection d.ξ d.η I_mem_upper).continuousAt
    have ht := (hΘ.differentiableAt (upper_open.mem_nhds I_mem_upper)).continuousAt
    have hW := (d.potential_hasDerivAt hΘ I_mem_upper).continuousAt
    exact ((((hz.pow 2).mul ht).div_const 2).add (hz.mul hW)).add
      (coverSecond_hasDerivAt d hΘ I_mem_upper).continuousAt
  have ht0 : Tendsto (fun t=>secondMomentPrimitive d Θ (d.z (j : ℂ)) (δ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,secondMomentPrimitive_tip d hΘ0] using hc.tendsto.comp h0
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0 : ℝ)<1)
    (fun t ht=>secondMomentPrimitive_comp_hasDerivAt d hΘ _ (hδ t ht) (hup t ht)) hint ht0
    ((secondMoment_boundary_limit d h hu hΘ hexp hj).comp h1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)≤1),integral_Ioc_eq_integral_Ioo] at he
  simpa using he

#print axioms cover_firstMoment_value
#print axioms cover_secondMoment_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
