module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Defs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open Complex Polynomial CoverAux
open scoped ComplexConjugate

 theorem sqrt_upper_quadrant {z : ℂ} (hz : 0<z.im) :
    0<(Complex.sqrt z).re ∧ 0<(Complex.sqrt z).im := by
  have hn := Complex.abs_re_lt_norm.mpr (ne_of_gt hz)
  have hp : 0<(‖z‖+z.re)/2 := by linarith [neg_le_abs z.re]
  have hm : 0<(‖z‖-z.re)/2 := by linarith [le_abs_self z.re]
  rw [Complex.sqrt_eq_real_add_ite]
  simpa only [if_pos hz.le,one_mul,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add] using
    And.intro (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hm)

 theorem pi_tip_orientation (d : Data) (heta : 0<d.η) :
    0<(d.piValue I*conj (CoverAux.eval d.P (d.z I))).im := by
  let p := CoverAux.eval d.P (d.z I)
  let u := Complex.sqrt (d.z I-1)
  let v := Complex.sqrt (d.z I-(d.e : ℂ))
  have hz : 0<(d.z I).im := projection_mem_upper d.ξ heta I_mem_upper
  have hu := sqrt_upper_quadrant (z := d.z I-1) (by simpa using hz)
  have hv := sqrt_upper_quadrant (z := d.z I-(d.e : ℂ)) (by simpa using hz)
  have hp : p≠0 := by
    intro hh
    have hhpi := d.piValue_ne_zero heta I_mem_upper
    apply hhpi
    simp only [Data.piValue,show CoverAux.eval d.P (d.z I)=p from rfl,hh,zero_mul]
  have hn : 0<Complex.normSq p := Complex.normSq_pos.mpr hp
  have he : d.piValue I*conj p=(Complex.normSq p : ℂ)*(u*v) := by
    dsimp only [p,u,v]
    rw [Data.piValue]
    calc
      _ = (CoverAux.eval d.P (d.z I)*conj (CoverAux.eval d.P (d.z I)))*
        (Complex.sqrt (d.z I-1)*Complex.sqrt (d.z I-(d.e : ℂ))) := by ring
      _ = _ := by rw [Complex.mul_conj]
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact mul_pos hn (add_pos (mul_pos hu.1 hv.2) (mul_pos hu.2 hv.1))

/-- The marked tip sheet is selected without enclosing a square root: the
imaginary part of N(a)*conj(P(a)) has the same sign as the chosen product of
principal radicals. This is a polynomial expression in the box coordinates. -/
theorem tip_mark_of_polynomial_guard (d : Data) (heta : 0<d.η)
    (hchar : d.N^2-d.E=C d.A*d.H^2*d.Q*branches d.roots)
    (hguard : 0<(CoverAux.eval d.N (d.z I)*conj (CoverAux.eval d.P (d.z I))).im) :
    CoverAux.eval d.N (((d.ξ : ℂ)+(d.η : ℂ)*I))=d.piValue I := by
  have hc := congrArg (fun q : Polynomial ℝ=>CoverAux.eval q (d.z I)) hchar
  have hQ : CoverAux.eval d.Q (d.z I)=0 := by
    simp only [Data.Q,eval_add,eval_pow,eval_sub,eval_X,eval_C,Data.z_I,add_sub_cancel_left]
    simp only [mul_pow,Complex.I_sq]
    push_cast
    ring
  simp only [CoverAux.eval_sub,CoverAux.eval_pow,CoverAux.eval_mul,CoverAux.eval_C,hQ,mul_zero,zero_mul] at hc
  have hs : (CoverAux.eval d.N (d.z I))^2=(d.piValue I)^2 := by
    rw [d.piValue_sq]
    exact sub_eq_zero.mp hc
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with he | he
  · simpa only [Data.z_I] using he
  · have hp := pi_tip_orientation d heta
    rw [he,neg_mul,Complex.neg_im] at hguard
    linarith

#print axioms pi_tip_orientation
#print axioms tip_mark_of_polynomial_guard
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

