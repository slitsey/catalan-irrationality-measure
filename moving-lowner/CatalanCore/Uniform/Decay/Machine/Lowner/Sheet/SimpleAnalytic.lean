module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialContinuous
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Trace

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

structure SimpleAnalyticData (p : Simple.Parameters) (v : Simple.Coordinates) (j : ℝ) : Prop where
  phase_hol : DifferentiableOn ℂ (Trace.phase v.xi v.eta p.charges) upper
  phase_odd : ∀ w ∈ upper, Trace.phase v.xi v.eta p.charges (deck w) = -Trace.phase v.xi v.eta p.charges w
  W_hol : DifferentiableOn ℂ (Trace.potential v.xi v.eta p.charges) upper
  W_zero : Trace.potential v.xi v.eta p.charges I = 0
  W_odd : ∀ w ∈ upper, Trace.potential v.xi v.eta p.charges (deck w) = -Trace.potential v.xi v.eta p.charges w
  W_deriv : ∀ w ∈ upper, HasDerivAt (Trace.potential v.xi v.eta p.charges)
    (Trace.phase v.xi v.eta p.charges w * deriv (projection v.xi v.eta) w) w
  W_boundary : ∀ x : ℝ, x ≠ 0 → ContinuousWithinAt (Trace.potential v.xi v.eta p.charges) upper (x : ℂ)
  W_raw : Tendsto (Trace.potential v.xi v.eta p.charges) (𝓝[upper] (rawRealSheet v.xi v.eta j))
    (𝓝 (Trace.potential v.xi v.eta p.charges (rawRealSheet v.xi v.eta j)))
  W_raw_re : (Trace.potential v.xi v.eta p.charges (rawRealSheet v.xi v.eta j)).re = 0
  W_deck_re : (Trace.potential v.xi v.eta p.charges (deck (rawRealSheet v.xi v.eta j))).re = 0
  W_raw_im : (Trace.potential v.xi v.eta p.charges (rawRealSheet v.xi v.eta j)).im < 0

 theorem simple_analytic_data (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (hv : Simple.Shape p v) (hRight : ∀ t : ℝ, 1 ≤ t → p.N v.v t < 0)
    (hj : j < -(p.g : ℝ)) (hzero : Primitive.U v.xi v.eta p.charges j = 0)
    (hheight : 0 < j+Trace.firstMoment p.charges/2) : SimpleAnalyticData p v j := by
  have hm := Trace.ClosedProbe.moments p v hv hRight
  have hp : DifferentiableOn ℂ (Trace.phase v.xi v.eta p.charges) upper :=
    fun w hw => (Trace.phase_analyticAt v.xi v.eta p.charges hv.eta_pos hw).differentiableAt.differentiableWithinAt
  have hodd : ∀ w ∈ upper, Trace.phase v.xi v.eta p.charges (deck w) = -Trace.phase v.xi v.eta p.charges w := by
    obtain ⟨ε,hε,had⟩ := Trace.ClosedProbe.exists_admissible p v hv
    have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
    obtain ⟨Θ,hΘ,hexp,hzero,hodd⟩ := (Trace.ClosedProbe.coverData p v ε).exists_phase had
    have he := Trace.ClosedProbe.phase_eq p v hv hRight ε hε0 had hΘ hexp hzero
    intro w hw
    rw [←he (deck_mem_upper hw),hodd w hw,he hw]
  refine ⟨hp,hodd,?_,Trace.potential_I _ _ _ hv.eta_pos hm,
    (fun w hw => Trace.ClosedProbe.potential_odd p v hv hRight hw),?_,?_,?_,?_,?_,?_⟩
  · exact fun w hw => (Trace.potential_analyticAt v.xi v.eta p.charges hv.eta_pos hw).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [(hasDerivAt_projection v.xi v.eta hw).deriv]
    exact Trace.potential_hasDerivAt v.xi v.eta p.charges hv.eta_pos hm.radical hw
  · exact fun x hx => Trace.potential_continuousWithinAt v.xi v.eta p.charges x hv.eta_pos hx
  · rw [rawRealSheet_eq_coordinate]
    exact (Trace.potential_continuousWithinAt v.xi v.eta p.charges _ hv.eta_pos (Primitive.w_positive v.xi v.eta j hv.eta_pos).ne').tendsto
  · rw [rawRealSheet_eq_coordinate,Trace.potential_real_re _ _ _ _ hv.eta_pos,hzero]
  · rw [rawRealSheet_eq_coordinate,Trace.potential_deck_real_re _ _ _ _ hv.eta_pos hm.logarithmic,hzero,neg_zero]
  · rw [rawRealSheet_eq_coordinate,Trace.potential_left_im _ _ _ _ hv.eta_pos hm.weight (Trace.ClosedProbe.junction_left_charges p hj)]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hheight

 theorem simplePotential_continuous (p : Simple.Parameters) (v : Simple.Coordinates) {j : ℝ}
    (H : Trace.HeightClockPair v.xi v.eta p.charges j) (A : SimpleAnalyticData p v j) :
    Continuous (reflectedPotential H.geometry.leg v.xi v.eta j (Trace.potential v.xi v.eta p.charges)) :=
  reflectedPotential_continuous _ _ _ _ _
    (upperPotential_continuousOn_closedUpper H.geometry.leg H.eta_pos H.geometry.tip H.junction H.geometry.upper
      A.W_hol A.W_zero A.W_odd H.geometry.clocked A.W_boundary A.W_raw_re A.W_deck_re)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simple_analytic_data
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simplePotential_continuous
