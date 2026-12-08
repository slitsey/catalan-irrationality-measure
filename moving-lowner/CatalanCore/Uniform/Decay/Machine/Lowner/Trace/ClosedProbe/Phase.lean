module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.CoverDerivative
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Complex Filter Set Topology

 theorem cover_deriv (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (ε : ℝ)
    (hε : ε ≠ 0) (had : (coverData p v ε).Admissible) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w ∈ CoverAux.upper, Complex.exp (Θ w) = (coverData p v ε).phaseExp w)
    {w : ℂ} (hw : w ∈ CoverAux.upper) : deriv Θ w = phaseDifferential v.xi v.eta p.charges w := by
  by_cases hi : w = I
  · subst w
    have hT := (hΘ.analyticAt (CoverAux.upper_open.mem_nhds CoverAux.I_mem_upper)).deriv.continuousAt
    have hP := (phase_analyticAt v.xi v.eta p.charges hv.eta_pos CoverAux.I_mem_upper).deriv.continuousAt
    have heq : deriv Θ =ᶠ[𝓝[≠] I] deriv (phase v.xi v.eta p.charges) := by
      filter_upwards [self_mem_nhdsWithin,
        (show ∀ᶠ w in 𝓝[≠] I, w ∈ CoverAux.upper from nhdsWithin_le_nhds (CoverAux.upper_open.mem_nhds CoverAux.I_mem_upper))] with w hi hw
      have hwi : w ≠ I := by simpa using hi
      rw [cover_deriv_off_tip p v hv hRight ε hε had hΘ hexp hw hwi,
        (phase_hasDerivAt v.xi v.eta p.charges hv.eta_pos hw).deriv]
    have he : deriv Θ I = deriv (phase v.xi v.eta p.charges) I :=
      tendsto_nhds_unique (hT.tendsto.mono_left nhdsWithin_le_nhds)
        ((hP.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)
    rw [he, (phase_hasDerivAt v.xi v.eta p.charges hv.eta_pos CoverAux.I_mem_upper).deriv]
  · exact cover_deriv_off_tip p v hv hRight ε hε had hΘ hexp hw hi

/-- Until the infinity normalization is imposed, the tip fixes the additive
constant to the logarithmic moment. -/
 theorem phase_eq_sub_moment (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (ε : ℝ)
    (hε : ε ≠ 0) (had : (coverData p v ε).Admissible) {Θ : ℂ → ℂ} (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (hexp : ∀ w ∈ CoverAux.upper, Complex.exp (Θ w) = (coverData p v ε).phaseExp w)
    (hzero : Θ I = 0) : CoverAux.upper.EqOn Θ
      (fun w => phase v.xi v.eta p.charges w-(Primitive.logarithmicMoment v.xi v.eta p.charges:ℂ)) := by
  apply CoverAux.upper_open.eqOn_of_deriv_eq CoverAux.upper_convex.isPreconnected hΘ
    (fun w hw => ((phase_analyticAt v.xi v.eta p.charges hv.eta_pos hw).differentiableAt.hasDerivAt.sub_const
      (Primitive.logarithmicMoment v.xi v.eta p.charges:ℂ)).differentiableAt.differentiableWithinAt)
  · intro w hw
    rw [cover_deriv p v hv hRight ε hε had hΘ hexp hw,
      (((phase_hasDerivAt v.xi v.eta p.charges hv.eta_pos hw).sub_const
        (Primitive.logarithmicMoment v.xi v.eta p.charges:ℂ)).deriv)]
  · exact CoverAux.I_mem_upper
  · rw [hzero,phase_I_formula v.xi v.eta p.charges hv.eta_pos,charges_weight p]
    push_cast
    ring

#print axioms cover_deriv
#print axioms phase_eq_sub_moment
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe

