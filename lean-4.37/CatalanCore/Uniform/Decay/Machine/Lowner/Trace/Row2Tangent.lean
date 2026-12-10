module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2FiniteEnd
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Complex

 theorem phase_deck_junction_re_neg (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {j : ℝ} (hj : j < -(Numbers.g:ℝ)) :
    (phase v.xi v.eta charges ((-(Primitive.w v.xi v.eta j)⁻¹:ℝ):ℂ)).re < 0 := by
  have hh := phase_deck_real_re v.xi v.eta charges j hn.eta_pos (logarithmic_balance v hn hb)
    (junction_off_charges hj)
  simp only [CoverAux.deck,←Complex.ofReal_inv,←Complex.ofReal_neg] at hh
  rw [hh,phase_real_re_eq_U_deriv v.xi v.eta charges j hn.eta_pos (radical_balance v hn hb)
    (junction_off_charges hj)]
  exact neg_neg_of_pos (U_deriv_junction v hn hb hj)

/-- In the increasing Im-W parameter, the physical arc arrives at J with a
strictly negative imaginary tangent, exactly the sign used by Sheet. -/
 theorem junction_tangent_im_neg (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) {j : ℝ} (hj : j < -(Numbers.g:ℝ)) :
    let u := -(Primitive.w v.xi v.eta j)⁻¹
    (CoverAux.zPrime v.eta (u:ℂ)*
      ((deriv (potentialExtension v.xi v.eta charges u) (u:ℂ))⁻¹*I)).im < 0 := by
  let u := -(Primitive.w v.xi v.eta j)⁻¹
  have hu := regular_deck_coordinate v.xi v.eta charges hn.eta_pos (junction_off_charges hj)
  obtain ⟨ha,hval,heq⟩ := potentialExtension_spec v.xi v.eta charges u hn.eta_pos hu
  have hd := deriv_extension_eq v.xi v.eta charges u hn.eta_pos (radical_balance v hn hb) hu ha heq
  have hneg : (phase v.xi v.eta charges (u:ℂ)).re < 0 := phase_deck_junction_re_neg v hn hb hj
  have hP : phase v.xi v.eta charges (u:ℂ) ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at hneg
    exact lt_irrefl _ hneg
  have hZ := zPrime_real_ne_zero v.eta u hn.eta_pos
  change (CoverAux.zPrime v.eta (u:ℂ)*
    ((deriv (potentialExtension v.xi v.eta charges u) (u:ℂ))⁻¹*I)).im < 0
  rw [hd]
  have hc : CoverAux.zPrime v.eta (u:ℂ)*
      ((phase v.xi v.eta charges (u:ℂ)*CoverAux.zPrime v.eta (u:ℂ))⁻¹*I) =
      I/phase v.xi v.eta charges (u:ℂ) := by
    field_simp [hP,hZ]
    <;> ring
  rw [hc]
  simp only [Complex.div_im,Complex.I_im,Complex.I_re,one_mul,zero_mul,zero_div,sub_zero]
  exact div_neg_of_neg_of_pos hneg (Complex.normSq_pos.mpr hP)

#print axioms junction_tangent_im_neg
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

