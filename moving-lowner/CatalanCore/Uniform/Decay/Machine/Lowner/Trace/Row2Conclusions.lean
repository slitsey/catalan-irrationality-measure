module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Signs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Unimodal
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Set

private theorem off_charges_of_not_mem {t : ℝ} (ht : t ∉ (charges.map Prod.fst).toFinset) :
    ∀ q ∈ charges, t ≠ q.1 := by
  intro q hq he
  exact ht (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,he.symm⟩))

 theorem U_strictMono (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v) (hb : Numbers.Box v) :
    StrictMonoOn (Primitive.U v.xi v.eta charges) (Iic v.s) := by
  apply strictMonoOn_Iic_of_deriv_pos_off_finset
    (Primitive.U_continuous v.xi v.eta charges hn.eta_pos) (charges.map Prod.fst).toFinset
  intro t ht hF
  exact U_deriv_pos v hn hb ht (off_charges_of_not_mem hF)

 theorem U_strictAnti (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v) (hb : Numbers.Box v) :
    StrictAntiOn (Primitive.U v.xi v.eta charges) (Ici v.s) := by
  apply strictAntiOn_Ici_of_deriv_neg_off_finset
    (Primitive.U_continuous v.xi v.eta charges hn.eta_pos) (charges.map Prod.fst).toFinset
  intro t ht hF
  exact U_deriv_neg v hn hb ht (off_charges_of_not_mem hF)

 theorem junction_off_charges {j : ℝ} (hj : j < -(Numbers.g:ℝ)) :
    ∀ q ∈ charges, j ≠ q.1 := by
  intro q hq
  simp only [charges,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl <;>
    norm_num [Numbers.g,Numbers.e,Numbers.c] at hj ⊢ <;> linarith

 theorem U_deriv_junction (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {j : ℝ} (hj : j < -(Numbers.g:ℝ)) :
    0 < deriv (Primitive.U v.xi v.eta charges) j := by
  apply U_deriv_pos v hn hb (by
    have hg : (0:ℝ)<Numbers.g := by norm_num [Numbers.g]
    linarith [hn.s_pos])
  exact junction_off_charges hj

 theorem real_signs (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {j : ℝ} (hj : j < -(Numbers.g:ℝ))
    (hzero : Primitive.U v.xi v.eta charges j = 0) :
    0 < Primitive.L v.xi v.eta charges ∧
    (∀ t < j, Primitive.U v.xi v.eta charges t < 0) ∧
    (∀ t, j < t → 0 < Primitive.U v.xi v.eta charges t) ∧
    (∀ t, Primitive.U v.xi v.eta charges t ≤ Primitive.U v.xi v.eta charges v.s) := by
  apply real_signs_of_monotone_limits
    (show j<v.s by
      have hg : (0:ℝ)<Numbers.g := by norm_num [Numbers.g]
      linarith [hn.s_pos])
    (U_strictMono v hn hb) (U_strictAnti v hn hb)
    (Primitive.U_tendsto_atBot v.xi v.eta charges hn.eta_pos (radical_balance v hn hb) (logarithmic_balance v hn hb))
    (Primitive.U_tendsto_atTop v.xi v.eta charges hn.eta_pos (radical_balance v hn hb)) hzero

 theorem probe_max (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) (t : ℝ) :
    Primitive.U v.xi v.eta charges t ≤ Primitive.U v.xi v.eta charges v.s := by
  rcases le_total t v.s with ht|ht
  · exact (U_strictMono v hn hb).monotoneOn ht le_rfl ht
  · exact (U_strictAnti v hn hb).antitoneOn le_rfl ht ht

 theorem junction_extension (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {j : ℝ} (hj : j < -(Numbers.g:ℝ)) :
    let u := Primitive.w v.xi v.eta j
    AnalyticAt ℂ (potentialExtension v.xi v.eta charges u) (u:ℂ) ∧
      potentialExtension v.xi v.eta charges u (u:ℂ) = potential v.xi v.eta charges (u:ℂ) ∧
      potentialExtension v.xi v.eta charges u =ᶠ[nhdsWithin (u:ℂ) CoverAux.upper] potential v.xi v.eta charges ∧
      deriv (potentialExtension v.xi v.eta charges u) (u:ℂ) ≠ 0 := by
  let u := Primitive.w v.xi v.eta j
  have hu := regular_coordinate v.xi v.eta charges hn.eta_pos (junction_off_charges hj)
  obtain ⟨ha,hval,heq⟩ := potentialExtension_spec v.xi v.eta charges u hn.eta_pos hu
  refine ⟨ha,hval,heq,?_⟩
  apply potentialExtension_deriv_ne_zero v.xi v.eta charges u hn.eta_pos (radical_balance v hn hb) hu
  rw [phase_real_re_eq_U_deriv v.xi v.eta charges j hn.eta_pos (radical_balance v hn hb) (junction_off_charges hj)]
  exact (U_deriv_junction v hn hb hj).ne'

#print axioms real_signs
#print axioms probe_max
#print axioms U_deriv_junction
#print axioms junction_extension
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

