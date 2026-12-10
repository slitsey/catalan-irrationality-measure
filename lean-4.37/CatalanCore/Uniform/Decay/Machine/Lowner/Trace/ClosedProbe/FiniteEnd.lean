module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Conclusions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.DeckPhase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ChargeBoundary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Anchor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.BoundaryOdd
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Complex Filter Topology

 theorem potential_odd (p : Parameters) (v : Coordinates) (hv : Shape p v) (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0)
    {w : ℂ} (hw : w ∈ CoverAux.upper) :
    potential v.xi v.eta p.charges (CoverAux.deck w) = -potential v.xi v.eta p.charges w := by
  obtain ⟨ε,hε,had⟩ := exists_admissible p v hv
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  obtain ⟨Θ,hΘ,hexp,hzero,hodd⟩ := (coverData p v ε).exists_phase had
  have he := cover_potential_eq_explicit (coverData p v ε) p.charges hv.eta_pos (moments p v hv hRight)
    hΘ (phase_eq p v hv hRight ε hε0 had hΘ hexp hzero)
  change CoverAux.upper.EqOn ((coverData p v ε).potential Θ) (potential v.xi v.eta p.charges) at he
  rw [←he (CoverAux.deck_mem_upper hw),(coverData p v ε).potential_odd hΘ hodd w hw,he hw]

 theorem potential_boundary_odd (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {u : ℝ} (hu : u ≠ 0) :
    potential v.xi v.eta p.charges ((-u⁻¹:ℝ):ℂ) = -potential v.xi v.eta p.charges (u:ℂ) := by
  exact CoverAux.boundary_odd_of_limits (W := potential v.xi v.eta p.charges)
    (boundary := fun r => potential v.xi v.eta p.charges (r:ℂ))
    (fun w hw => potential_odd p v hv hRight hw)
    (fun r hr => (potential_continuousWithinAt v.xi v.eta p.charges r hv.eta_pos hr).tendsto) hu

 theorem junction_left_charges (p : Parameters) {j : ℝ} (hj : j < -(p.g:ℝ)) :
    ∀ q ∈ p.charges, j < q.1 := by
  intro q hq
  simp only [Parameters.charges,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;>
    dsimp only at * <;> linarith [g_positive p,e_gt_one p]

/-- The finite end of the positive locus is the negative real cover coordinate.
Its analytic extension is noncritical and its height has the required sign. -/
 theorem positive_end_extension (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {j : ℝ} (hj : j < -(p.g:ℝ))
    (hzero : Primitive.U v.xi v.eta p.charges j = 0)
    (hheight : 0 < j+firstMoment p.charges/2) :
    let u := -(Primitive.w v.xi v.eta j)⁻¹
    AnalyticAt ℂ (potentialExtension v.xi v.eta p.charges u) (u:ℂ) ∧
      potentialExtension v.xi v.eta p.charges u =ᶠ[𝓝[CoverAux.upper] (u:ℂ)] potential v.xi v.eta p.charges ∧
      deriv (potentialExtension v.xi v.eta p.charges u) (u:ℂ) ≠ 0 ∧
      (potentialExtension v.xi v.eta p.charges u (u:ℂ)).re = 0 ∧
      (potentialExtension v.xi v.eta p.charges u (u:ℂ)).im = Real.pi*(j+firstMoment p.charges/2) ∧
      0 < (potentialExtension v.xi v.eta p.charges u (u:ℂ)).im := by
  let u := -(Primitive.w v.xi v.eta j)⁻¹
  have ht := junction_off_charges p hj
  have hu := regular_deck_coordinate v.xi v.eta p.charges hv.eta_pos ht
  obtain ⟨ha,hval,heq⟩ := potentialExtension_spec v.xi v.eta p.charges u hv.eta_pos hu
  have hph : (phase v.xi v.eta p.charges (u:ℂ)).re =
      -(phase v.xi v.eta p.charges (Primitive.w v.xi v.eta j:ℂ)).re := by
    simpa only [CoverAux.deck,←Complex.ofReal_inv,←Complex.ofReal_neg] using
      phase_deck_real_re v.xi v.eta p.charges j hv.eta_pos (logarithmic_balance p v hv hRight) ht
  have hp : 0 < (phase v.xi v.eta p.charges (Primitive.w v.xi v.eta j:ℂ)).re := by
    rw [phase_real_re_eq_U_deriv v.xi v.eta p.charges j hv.eta_pos (radical_balance p v hv hRight) ht]
    exact U_deriv_junction p v hv hRight hj
  have hd := potentialExtension_deriv_ne_zero v.xi v.eta p.charges u hv.eta_pos
    (radical_balance p v hv hRight) hu (by rw [hph]; exact (neg_neg_of_pos hp).ne)
  have ho := potential_boundary_odd p v hv hRight (Primitive.w_positive v.xi v.eta j hv.eta_pos).ne'
  have hraw := potential_left_im v.xi v.eta p.charges j hv.eta_pos (charges_weight p) (junction_left_charges p hj)
  have hre := potential_real_re v.xi v.eta p.charges j hv.eta_pos
  have hr : (potentialExtension v.xi v.eta p.charges u (u:ℂ)).re=0 := by
    rw [hval,ho,Complex.neg_re,hre,hzero,neg_zero]
  have hi : (potentialExtension v.xi v.eta p.charges u (u:ℂ)).im=Real.pi*(j+firstMoment p.charges/2) := by
    rw [hval,ho,Complex.neg_im,hraw]
    ring
  exact ⟨ha,heq,hd,hr,hi,by rw [hi]; exact mul_pos Real.pi_pos hheight⟩

#print axioms potential_boundary_odd
#print axioms positive_end_extension
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe

