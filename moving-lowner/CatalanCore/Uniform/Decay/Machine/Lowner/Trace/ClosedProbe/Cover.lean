module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Moments
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Complex Filter Topology

/-- Cover's cubic and noncritical conclusions for the actual explicit potential. -/
 theorem explicit_cover (p : Parameters) (v : Coordinates) (hv : Shape p v) (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) :
    (∀ w ∈ CoverAux.upper, AnalyticAt ℂ (potential v.xi v.eta p.charges) w) ∧
      potential v.xi v.eta p.charges I = 0 ∧
      analyticOrderAt (potential v.xi v.eta p.charges) I = 3 ∧
      (∀ w ∈ CoverAux.upper, 0 < (potential v.xi v.eta p.charges w).im →
        deriv (potential v.xi v.eta p.charges) w ≠ 0) := by
  obtain ⟨ε,hε,had⟩ := exists_admissible p v hv
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  let d := coverData p v ε
  obtain ⟨Θ,hΘ,he,hzero,hodd⟩ := d.exists_phase had
  have hp := phase_eq p v hv hRight ε hε0 had hΘ he hzero
  have hexp : ∀ w ∈ CoverAux.upper, Complex.exp (phase v.xi v.eta p.charges w) = d.phaseExp w := by
    intro w hw
    rw [←hp hw]
    exact he w hw
  have hP : DifferentiableOn ℂ (phase v.xi v.eta p.charges) CoverAux.upper :=
    fun w hw => (phase_analyticAt v.xi v.eta p.charges hv.eta_pos hw).differentiableAt.differentiableWithinAt
  have hEq := cover_potential_eq_explicit d p.charges hv.eta_pos (moments p v hv hRight) hP (fun _ _ => rfl)
  change CoverAux.upper.EqOn (d.potential (phase v.xi v.eta p.charges)) (potential v.xi v.eta p.charges) at hEq
  have hGerm : ∀ w ∈ CoverAux.upper,
      d.potential (phase v.xi v.eta p.charges) =ᶠ[𝓝 w] potential v.xi v.eta p.charges := by
    intro w hw
    filter_upwards [CoverAux.upper_open.mem_nhds hw] with z hz
    exact hEq hz
  refine ⟨fun w hw => potential_analyticAt v.xi v.eta p.charges hv.eta_pos hw,
    potential_I v.xi v.eta p.charges hv.eta_pos (moments p v hv hRight),?_,?_⟩
  · rw [←analyticOrderAt_congr (hGerm I CoverAux.I_mem_upper)]
    exact d.potential_order_I had hP
      (phase_I v.xi v.eta p.charges hv.eta_pos (moments p v hv hRight)) hexp
  · intro w hw hpos
    rw [←(hGerm w hw).deriv_eq]
    have hi : w ≠ I := by
      intro he
      rw [he,potential_I v.xi v.eta p.charges hv.eta_pos (moments p v hv hRight),Complex.zero_im] at hpos
      exact lt_irrefl _ hpos
    intro hc
    have hh := d.critical_over_H had hexp
      (fun z hz => (d.potential_hasDerivAt hP hz).deriv) hw hi hc
    have he : (ε:ℂ)=0 := by simpa only [d,coverData,CoverAux.eval_C] using hh
    exact hε0 (Complex.ofReal_eq_zero.mp he)

#print axioms explicit_cover
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
