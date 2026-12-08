module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Differential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Normalization

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Set

noncomputable def phaseDifferential (ξ η : ℝ) (charges : List (ℝ × ℝ)) (w : ℂ) : ℂ :=
  (charges.map fun q => (q.2 : ℂ) *
    (((Primitive.w ξ η q.1 : ℂ) + (Primitive.w ξ η q.1 : ℂ)⁻¹) /
      ((w - (Primitive.w ξ η q.1 : ℂ)) * (w + (Primitive.w ξ η q.1 : ℂ)⁻¹)))).sum

theorem phase_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    {w : ℂ} (hw : 0 < w.im) : HasDerivAt (phase ξ η charges) (phaseDifferential ξ η charges w) w := by
  have hs : HasDerivAt (fun v => (charges.map fun q =>
      (q.2 : ℂ) * Complex.log (ratio ξ η q.1 v)).sum) (phaseDifferential ξ η charges w) w := by
    induction charges with
    | nil => simpa only [List.map_nil, List.sum_nil, phaseDifferential] using hasDerivAt_const w (0 : ℂ)
    | cons q qs ih =>
      simpa only [List.map_cons, List.sum_cons, phaseDifferential] using
        ((log_ratio_hasDerivAt ξ η q.1 hη hw).const_mul (q.2 : ℂ)).fun_add ih
  exact hs.const_add ((Real.pi : ℂ) * I)

/-- Equality of the rational differentials and the tip mark identifies Cover's phase. -/
theorem phase_eq_of_differential (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hm : Moments ξ η charges) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ CoverAux.upper) (hzero : Θ I = 0)
    (hd : ∀ w ∈ CoverAux.upper, deriv Θ w = phaseDifferential ξ η charges w) :
    CoverAux.upper.EqOn Θ (phase ξ η charges) := by
  apply CoverAux.upper_open.eqOn_of_deriv_eq CoverAux.upper_convex.isPreconnected hΘ
    (fun w hw => (phase_analyticAt ξ η charges hη hw).differentiableAt.differentiableWithinAt)
  · intro w hw
    rw [hd w hw, (phase_hasDerivAt ξ η charges hη hw).deriv]
  · exact CoverAux.I_mem_upper
  · rw [hzero, phase_I ξ η charges hη hm]

/-- The normalized primitive supplied by Cover is the explicit logarithmic potential. -/
theorem cover_potential_eq_explicit (d : CoverAux.Data) (charges : List (ℝ × ℝ))
    (hη : 0 < d.η) (hm : Moments d.ξ d.η charges) {Θ : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ CoverAux.upper)
    (heq : CoverAux.upper.EqOn Θ (phase d.ξ d.η charges)) :
    CoverAux.upper.EqOn (d.potential Θ) (potential d.ξ d.η charges) := by
  apply CoverAux.upper_open.eqOn_of_deriv_eq CoverAux.upper_convex.isPreconnected
    (fun w hw => (d.potential_hasDerivAt hΘ hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (potential_hasDerivAt d.ξ d.η charges hη hm.radical hw).differentiableAt.differentiableWithinAt)
  · intro w hw
    rw [(d.potential_hasDerivAt hΘ hw).deriv,
      (potential_hasDerivAt d.ξ d.η charges hη hm.radical hw).deriv, heq hw]
  · exact CoverAux.I_mem_upper
  · rw [d.potential_I, potential_I d.ξ d.η charges hη hm]

#print axioms phase_eq_of_differential
#print axioms cover_potential_eq_explicit

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
