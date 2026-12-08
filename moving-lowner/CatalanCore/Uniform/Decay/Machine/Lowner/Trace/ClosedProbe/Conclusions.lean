module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe.Signs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Unimodal
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe
open CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Set

private theorem off_charges_of_not_mem (p : Parameters) {t : ℝ} (ht : t ∉ (p.charges.map Prod.fst).toFinset) :
    ∀ q ∈ p.charges, t ≠ q.1 := by
  intro q hq he
  exact ht (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,he.symm⟩))

 theorem U_strictMono (p : Parameters) (v : Coordinates) (hv : Shape p v) (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) :
    StrictMonoOn (Primitive.U v.xi v.eta p.charges) (Iic v.s) := by
  apply strictMonoOn_Iic_of_deriv_pos_off_finset
    (Primitive.U_continuous v.xi v.eta p.charges hv.eta_pos) (p.charges.map Prod.fst).toFinset
  intro t ht hF
  exact U_deriv_pos p v hv hRight ht (off_charges_of_not_mem p hF)

 theorem U_strictAnti (p : Parameters) (v : Coordinates) (hv : Shape p v) (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) :
    StrictAntiOn (Primitive.U v.xi v.eta p.charges) (Ici v.s) := by
  apply strictAntiOn_Ici_of_deriv_neg_off_finset
    (Primitive.U_continuous v.xi v.eta p.charges hv.eta_pos) (p.charges.map Prod.fst).toFinset
  intro t ht hF
  exact U_deriv_neg p v hv hRight ht (off_charges_of_not_mem p hF)

 theorem junction_off_charges (p : Parameters) {j : ℝ} (hj : j < -(p.g:ℝ)) :
    ∀ q ∈ p.charges, j ≠ q.1 := by
  intro q hq
  simp only [Parameters.charges,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;>
    dsimp only at * <;> linarith [g_positive p,e_gt_one p]

 theorem U_deriv_junction (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {j : ℝ} (hj : j < -(p.g:ℝ)) :
    0 < deriv (Primitive.U v.xi v.eta p.charges) j := by
  apply U_deriv_pos p v hv hRight (by
    have hg := g_positive p
    linarith [hv.s_pos])
  exact junction_off_charges p hj

 theorem real_signs (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {j : ℝ} (hj : j < -(p.g:ℝ))
    (hzero : Primitive.U v.xi v.eta p.charges j = 0) :
    0 < Primitive.L v.xi v.eta p.charges ∧
    (∀ t < j, Primitive.U v.xi v.eta p.charges t < 0) ∧
    (∀ t, j < t → 0 < Primitive.U v.xi v.eta p.charges t) ∧
    (∀ t, Primitive.U v.xi v.eta p.charges t ≤ Primitive.U v.xi v.eta p.charges v.s) := by
  apply real_signs_of_monotone_limits
    (show j<v.s by
      have hg := g_positive p
      linarith [hv.s_pos])
    (U_strictMono p v hv hRight) (U_strictAnti p v hv hRight)
    (Primitive.U_tendsto_atBot v.xi v.eta p.charges hv.eta_pos (radical_balance p v hv hRight) (logarithmic_balance p v hv hRight))
    (Primitive.U_tendsto_atTop v.xi v.eta p.charges hv.eta_pos (radical_balance p v hv hRight)) hzero

 theorem probe_max (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) (t : ℝ) :
    Primitive.U v.xi v.eta p.charges t ≤ Primitive.U v.xi v.eta p.charges v.s := by
  rcases le_total t v.s with ht|ht
  · exact (U_strictMono p v hv hRight).monotoneOn ht le_rfl ht
  · exact (U_strictAnti p v hv hRight).antitoneOn le_rfl ht ht

 theorem junction_extension (p : Parameters) (v : Coordinates) (hv : Shape p v)
    (hRight : ∀ t : ℝ, 1≤t → p.N v.v t<0) {j : ℝ} (hj : j < -(p.g:ℝ)) :
    let u := Primitive.w v.xi v.eta j
    AnalyticAt ℂ (potentialExtension v.xi v.eta p.charges u) (u:ℂ) ∧
      potentialExtension v.xi v.eta p.charges u (u:ℂ) = potential v.xi v.eta p.charges (u:ℂ) ∧
      potentialExtension v.xi v.eta p.charges u =ᶠ[nhdsWithin (u:ℂ) CoverAux.upper] potential v.xi v.eta p.charges ∧
      deriv (potentialExtension v.xi v.eta p.charges u) (u:ℂ) ≠ 0 := by
  let u := Primitive.w v.xi v.eta j
  have hu := regular_coordinate v.xi v.eta p.charges hv.eta_pos (junction_off_charges p hj)
  obtain ⟨ha,hval,heq⟩ := potentialExtension_spec v.xi v.eta p.charges u hv.eta_pos hu
  refine ⟨ha,hval,heq,?_⟩
  apply potentialExtension_deriv_ne_zero v.xi v.eta p.charges u hv.eta_pos (radical_balance p v hv hRight) hu
  rw [phase_real_re_eq_U_deriv v.xi v.eta p.charges j hv.eta_pos (radical_balance p v hv hRight) (junction_off_charges p hj)]
  exact (U_deriv_junction p v hv hRight hj).ne'

#print axioms real_signs
#print axioms probe_max
#print axioms U_deriv_junction
#print axioms junction_extension
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbe


