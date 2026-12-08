module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Conclusions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.DeckPhase
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ChargeBoundary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Anchor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.BoundaryOdd
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Complex Filter Topology

 theorem potential_odd (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v) (hb : Numbers.Box v)
    {w : ℂ} (hw : w ∈ CoverAux.upper) :
    potential v.xi v.eta charges (CoverAux.deck w) = -potential v.xi v.eta charges w := by
  obtain ⟨Θ,hΘ,hexp,hzero,hodd⟩ := (coverData v).exists_phase (coverData_admissible v hn hb)
  have he := cover_potential_eq_explicit (coverData v) charges hn.eta_pos (moments v hn hb)
    hΘ (phase_eq v hn hb hΘ hexp hzero)
  change CoverAux.upper.EqOn ((coverData v).potential Θ) (potential v.xi v.eta charges) at he
  rw [←he (CoverAux.deck_mem_upper hw),(coverData v).potential_odd hΘ hodd w hw,he hw]

 theorem potential_boundary_odd (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {u : ℝ} (hu : u ≠ 0) :
    potential v.xi v.eta charges ((-u⁻¹:ℝ):ℂ) = -potential v.xi v.eta charges (u:ℂ) := by
  exact CoverAux.boundary_odd_of_limits (W := potential v.xi v.eta charges)
    (boundary := fun r => potential v.xi v.eta charges (r:ℂ))
    (fun w hw => potential_odd v hn hb hw)
    (fun r hr => (potential_continuousWithinAt v.xi v.eta charges r hn.eta_pos hr).tendsto) hu

 theorem junction_left_charges {j : ℝ} (hj : j < -(Numbers.g:ℝ)) :
    ∀ q ∈ charges, j < q.1 := by
  intro q hq
  simp only [charges,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;>
    norm_num [Numbers.g,Numbers.e,Numbers.c] at hj ⊢ <;> linarith

/-- The finite end of the positive locus is the negative real cover coordinate.
Its analytic extension is noncritical and its height has the required sign. -/
 theorem positive_end_extension (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {j : ℝ} (hj : j < -(Numbers.g:ℝ))
    (hzero : Primitive.U v.xi v.eta charges j = 0)
    (hheight : 0 < j+firstMoment charges/2) :
    let u := -(Primitive.w v.xi v.eta j)⁻¹
    AnalyticAt ℂ (potentialExtension v.xi v.eta charges u) (u:ℂ) ∧
      potentialExtension v.xi v.eta charges u =ᶠ[𝓝[CoverAux.upper] (u:ℂ)] potential v.xi v.eta charges ∧
      deriv (potentialExtension v.xi v.eta charges u) (u:ℂ) ≠ 0 ∧
      (potentialExtension v.xi v.eta charges u (u:ℂ)).re = 0 ∧
      (potentialExtension v.xi v.eta charges u (u:ℂ)).im = Real.pi*(j+firstMoment charges/2) ∧
      0 < (potentialExtension v.xi v.eta charges u (u:ℂ)).im := by
  let u := -(Primitive.w v.xi v.eta j)⁻¹
  have ht := junction_off_charges hj
  have hu := regular_deck_coordinate v.xi v.eta charges hn.eta_pos ht
  obtain ⟨ha,hval,heq⟩ := potentialExtension_spec v.xi v.eta charges u hn.eta_pos hu
  have hph : (phase v.xi v.eta charges (u:ℂ)).re =
      -(phase v.xi v.eta charges (Primitive.w v.xi v.eta j:ℂ)).re := by
    simpa only [CoverAux.deck,←Complex.ofReal_inv,←Complex.ofReal_neg] using
      phase_deck_real_re v.xi v.eta charges j hn.eta_pos (logarithmic_balance v hn hb) ht
  have hp : 0 < (phase v.xi v.eta charges (Primitive.w v.xi v.eta j:ℂ)).re := by
    rw [phase_real_re_eq_U_deriv v.xi v.eta charges j hn.eta_pos (radical_balance v hn hb) ht]
    exact U_deriv_junction v hn hb hj
  have hd := potentialExtension_deriv_ne_zero v.xi v.eta charges u hn.eta_pos
    (radical_balance v hn hb) hu (by rw [hph]; exact (neg_neg_of_pos hp).ne)
  have ho := potential_boundary_odd v hn hb (Primitive.w_positive v.xi v.eta j hn.eta_pos).ne'
  have hraw := potential_left_im v.xi v.eta charges j hn.eta_pos charges_weight (junction_left_charges hj)
  have hre := potential_real_re v.xi v.eta charges j hn.eta_pos
  have hr : (potentialExtension v.xi v.eta charges u (u:ℂ)).re=0 := by
    rw [hval,ho,Complex.neg_re,hre,hzero,neg_zero]
  have hi : (potentialExtension v.xi v.eta charges u (u:ℂ)).im=Real.pi*(j+firstMoment charges/2) := by
    rw [hval,ho,Complex.neg_im,hraw]
    ring
  exact ⟨ha,heq,hd,hr,hi,by rw [hi]; exact mul_pos Real.pi_pos hheight⟩

#print axioms potential_boundary_odd
#print axioms positive_end_extension
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

