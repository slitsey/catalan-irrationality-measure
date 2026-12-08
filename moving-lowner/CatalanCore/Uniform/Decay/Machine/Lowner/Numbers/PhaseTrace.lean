module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Bank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
open Complex Set Filter Topology Polynomial CoverAux Band Integrals
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : NumbersAlgebra D)

 theorem potential_trace_continuous : Continuous (rawPhase n.data n.potential) := by
  have hh := (finite_boundaryTrace_continuous n.data n.admissible n.endpoints_uncharged
    n.phase_spec.1 n.potential_differentiable n.phase_spec.2.1 n.potential_derivative).comp
    (Primitive.w_continuous n.data.ξ n.data.η).continuousOn
    (fun x (_ : x ∈ (univ : Set ℝ)) => ne_of_gt (rawLift_pos n.data n.admissible.η_pos x))
  exact continuousOn_univ.mp hh

 theorem phase_trace_measurable : Measurable (rawPhase n.data n.phase) := by
  have hc : ContinuousOn (rawPhase n.data n.phase) (↑(realTracePoints n.data) : Set ℝ)ᶜ :=
    (rawPhase_continuousOn n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1).mono (by
      intro x hx
      obtain ⟨hp,h1,he,_,_,_⟩ := realTracePoints_regular n.data n.admissible hx
      exact ⟨hp,h1,he⟩)
  exact hc.measurable_of_countable_compl (by simpa using (realTracePoints n.data).countable_toSet)

 theorem base_uncharged_open : IsOpen (baseUncharged n.data) := by
  have hp : Continuous (fun x : ℝ => CoverAux.eval n.data.P (x : ℂ)) :=
    (n.data.P.map (algebraMap ℝ ℂ)).continuous.comp Complex.continuous_ofReal
  exact (isOpen_ne_fun hp continuous_const).inter
    ((isOpen_ne_fun continuous_id continuous_const).inter (isOpen_ne_fun continuous_id continuous_const))

 theorem potential_trace_derivative_regular (x : ℝ) (hx : x ∉ realTracePoints n.data) :
    HasDerivAt (rawPhase n.data n.potential) (rawPhase n.data n.phase x) x := by
  obtain ⟨hp,h1,he,hH,hr,hN⟩ := realTracePoints_regular n.data n.admissible hx
  let j := rawLift n.data x
  have hj : j≠0 := ne_of_gt (rawLift_pos n.data n.admissible.η_pos x)
  have hjx : n.data.realProjection j=x := rawLift_projection n.data n.admissible.η_pos x
  obtain ⟨θ,v,hθ,hv,heθ,hev⟩ := regular_boundary_extension n.data n.admissible
    n.phase_spec.1 n.potential_differentiable n.phase_spec.2.1 n.potential_derivative hj
    (by simpa only [hjx] using hp) (by simpa only [hjx] using h1)
    (by simpa only [hjx] using he) (by simpa only [hjx] using hr)
  have hb : HasDerivAt (boundaryTrace n.potential) (deriv v (j : ℂ)) j :=
    hv.differentiableAt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq
      (boundaryTrace_eq_analytic_germ hv hev)
  have hh := hb.scomp x (Primitive.w_hasDerivAt n.data.ξ n.data.η x n.admissible.η_pos)
  have hz : zPrime n.data.η (j : ℂ)=((n.data.η/2*(1+j⁻¹^2) : ℝ) : ℂ) := by simp [zPrime]
  rw [boundary_derivative hv hθ hj hev heθ n.potential_derivative,hz] at hh
  have hrate := rawLift_speed n.data n.admissible.η_pos x
  change (n.data.η/2*(1+j⁻¹^2))*(j/Primitive.R n.data.ξ n.data.η x)=1 at hrate
  have hc : (j/Primitive.R n.data.ξ n.data.η x) •
      (θ j*((n.data.η/2*(1+j⁻¹^2) : ℝ) : ℂ))=rawPhase n.data n.phase x := by
    rw [Complex.real_smul]
    calc
      _ = θ j*((((n.data.η/2*(1+j⁻¹^2))*(j/Primitive.R n.data.ξ n.data.η x)) : ℝ) : ℂ) := by
        push_cast
        ring
      _ = θ j := by rw [hrate]; simp
      _ = rawPhase n.data n.phase x := by
        change θ j=boundaryTrace n.phase j
        exact (boundaryTrace_eq_analytic_germ hθ heθ).eq_of_nhds.symm
  exact hc ▸ hh

 theorem potential_trace_derivative {x : ℝ} (hx : x ∈ baseUncharged n.data) :
    HasDerivAt (rawPhase n.data n.potential) (rawPhase n.data n.phase x) x :=
  NumbersAux.derivative_of_finite_exceptions (realTracePoints n.data) x
    n.potential_trace_continuous.continuousAt
    ((rawPhase_continuousOn n.data n.admissible n.phase_spec.1.continuousOn n.phase_spec.2.1).continuousAt
      (n.base_uncharged_open.mem_nhds hx)) n.potential_trace_derivative_regular

 theorem potential_im_derivative {x : ℝ} (hx : x ∈ baseUncharged n.data) :
    HasDerivAt (fun t => (rawPhase n.data n.potential t).im) (rawPhase n.data n.phase x).im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (n.potential_trace_derivative hx)

#print axioms phase_trace_measurable
#print axioms potential_trace_derivative
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
