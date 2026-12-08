module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Differential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Phase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDefs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Polynomial Complex Set Filter Topology CoverAux

 theorem polynomial_cover_hasDerivAt_upper (d : Data) (p : Polynomial ℝ) {v : ℂ} (hv : v∈upper) :
    HasDerivAt (fun u=>CoverAux.eval p (d.z u))
      (CoverAux.eval p.derivative (d.z v)*Primitive.projectionDerivative d.η v) v := by
  have hd := ((p.map (algebraMap ℝ ℂ)).hasDerivAt (d.z v)).comp v
    (Primitive.projection_hasDerivAt d.ξ d.η (upper_ne_zero hv))
  simpa only [CoverAux.eval,Data.z,Polynomial.derivative_map,Function.comp_def] using hd

/-- The general cover phase has the characteristic logarithmic differential.
This identity holds even at zeros of the removable H factor. -/
theorem cover_phase_differential_upper (d : Data) (h : d.Admissible) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper)
    (hexp : ∀ v∈upper,Complex.exp (Θ v)=d.phaseExp v) {v : ℂ} (hv : v∈upper) :
    2*CoverAux.eval d.E (d.z v)*d.y v*deriv Θ v =
      (2*CoverAux.eval d.E (d.z v)*CoverAux.eval d.N.derivative (d.z v)-
        CoverAux.eval d.N (d.z v)*CoverAux.eval d.E.derivative (d.z v))*
      Primitive.projectionDerivative d.η v := by
  have ht := (hΘ.differentiableAt (upper_open.mem_nhds hv)).hasDerivAt
  have hp := (d.piValue_differentiable h.η_pos hv).hasDerivAt
  have hn := polynomial_cover_hasDerivAt_upper d d.N hv
  have hy := (d.y_differentiable h.η_pos hv).hasDerivAt
  have hE := polynomial_cover_hasDerivAt_upper d d.E hv
  have hex : (fun u=>Complex.exp (Θ u)*d.piValue u) =ᶠ[𝓝 v]
      (fun u=>CoverAux.eval d.N (d.z u)+d.y u) := by
    filter_upwards [upper_open.mem_nhds hv] with u hu
    rw [hexp u hu,Data.phaseExp,div_mul_cancel₀ _ (d.piValue_ne_zero h.η_pos hu)]
  have hsq : (fun u=>d.y u^2) =ᶠ[𝓝 v]
      (fun u=>CoverAux.eval d.N (d.z u)^2-d.piValue u^2) := by
    filter_upwards [upper_open.mem_nhds hv] with u hu
    exact d.y_sq h hu
  have hpsq : (fun u=>d.piValue u^2) =ᶠ[𝓝 v] (fun u=>CoverAux.eval d.E (d.z u)) :=
    Eventually.of_forall (fun u=>d.piValue_sq u)
  have he := Band.phase_differential_numerator ht hp hn hy hE
    (d.piValue_ne_zero h.η_pos hv) hex hsq hpsq
  change 2*CoverAux.eval d.E (d.z v)*d.y v*deriv Θ v = _ at he
  rw [he]
  ring

#print axioms cover_phase_differential_upper
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
