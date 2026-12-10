module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ResidueValues
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Polynomial Complex CatalanMeasure.Parametric

theorem double_root_of_three_linear_values {p : ℂ[X]} {L A B C c : ℂ}
    (hL : L ≠ 0) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hp : p=Polynomial.C L*(X-Polynomial.C A)^2*(X-Polynomial.C B)*(X-Polynomial.C C))
    (hc : p.IsRoot c) (hd : p.derivative.IsRoot c) : c=A := by
  have hvals : c=A ∨ c=B ∨ c=C := by
    rw [hp] at hc
    simpa only [Polynomial.IsRoot.def,eval_mul,eval_C,eval_pow,eval_sub,eval_X,
      mul_eq_zero,hL,false_or,pow_eq_zero_iff (by decide : 2 ≠ 0),sub_eq_zero,or_assoc] using hc
  have hvB : p.derivative.eval B=L*(B-A)^2*(B-C) := by
    rw [hp]
    simp only [derivative_mul,derivative_pow,derivative_C,derivative_X_sub_C,eval_add,eval_mul,
      eval_pow,eval_sub,eval_X,eval_C,eval_one]
    ring
  have hvC : p.derivative.eval C=L*(C-A)^2*(C-B) := by
    rw [hp]
    simp only [derivative_mul,derivative_pow,derivative_C,derivative_X_sub_C,eval_add,eval_mul,
      eval_pow,eval_sub,eval_X,eval_C,eval_one]
    ring
  rcases hvals with he|he|he
  · exact he
  · subst c
    have hn : L*(B-A)^2*(B-C) ≠ 0 := mul_ne_zero (mul_ne_zero hL (pow_ne_zero _ (sub_ne_zero.mpr hAB.symm))) (sub_ne_zero.mpr hBC)
    exact (hn (hvB.symm.trans hd)).elim
  · subst c
    have hn : L*(C-A)^2*(C-B) ≠ 0 := mul_ne_zero (mul_ne_zero hL (pow_ne_zero _ (sub_ne_zero.mpr hAC.symm))) (sub_ne_zero.mpr hBC.symm)
    exact (hn (hvC.symm.trans hd)).elim

theorem finite_residue_separation {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e) (b : Bool) :
    (if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ)) ≠ 0 ∧
    (if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ)) ≠
      -(if b then (AlgebraicData.b2 P : ℂ) else (AlgebraicData.b1 P : ℂ)) ∧
    -(if b then (AlgebraicData.b2 P : ℂ) else (AlgebraicData.b1 P : ℂ)) ≠ 0 := by
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast h.n_pos
  have hb : (0 : ℝ) < P.b0 := by exact_mod_cast h.positive_parameters.1
  have hq : (0 : ℝ) < P.q0 := by exact_mod_cast h.positive_parameters.2.1
  have hh : (0 : ℝ) < P.h0 := by exact_mod_cast h.positive_parameters.2.2.1
  have hb1 : 0 < AlgebraicData.b1 P := by unfold AlgebraicData.b1; exact div_pos hb hn
  have hb2 : 0 < AlgebraicData.b2 P := by unfold AlgebraicData.b2; exact div_pos hq hn
  have ha2 : 0 < AlgebraicData.a2 P/2 := by unfold AlgebraicData.a2; positivity
  have ha3 : AlgebraicData.b1 P < AlgebraicData.a3 P := by
    have he : AlgebraicData.a3 P-AlgebraicData.b1 P=((P.n0 : ℝ)+P.q0+P.g0+P.h0)/P.n0 := by
      unfold AlgebraicData.a3 AlgebraicData.b1
      ring
    have hpos : 0 < AlgebraicData.a3 P-AlgebraicData.b1 P := by rw [he]; apply div_pos _ hn; positivity
    linarith
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    constructor
    · exact_mod_cast (show -AlgebraicData.a3 P ≠ 0 by linarith)
    constructor
    · exact_mod_cast (show -AlgebraicData.a3 P ≠ -AlgebraicData.b1 P by linarith)
    · exact_mod_cast (show -AlgebraicData.b1 P ≠ 0 by linarith)
  · simp only [ite_true]
    have ha2C : (AlgebraicData.a2 P : ℂ)/2=((AlgebraicData.a2 P/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [ha2C]
    constructor
    · exact_mod_cast ne_of_gt ha2
    constructor
    · exact_mod_cast (show AlgebraicData.a2 P/2 ≠ -AlgebraicData.b2 P by linarith)
    · exact_mod_cast (show -AlgebraicData.b2 P ≠ 0 by linarith)

theorem finite_multiple_residue_value {P : Parameters} {d : AlgebraicData P}
    {e : CatalanCore.Uniform.Decay.Machine.RH.Ends} (h : QuarticRegular d e) (b : Bool) {c : ℂ}
    (hc : (finitePolePolynomial d b (finitePole b)).IsRoot c)
    (hd : (finitePolePolynomial d b (finitePole b)).derivative.IsRoot c) :
    c=(if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ)) := by
  have hp : finitePolePolynomial d b (finitePole b)=
      Polynomial.C (if b then 2 else -1)*
      (X-Polynomial.C (if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ)))^2*
      (X-Polynomial.C 0)*(X-Polynomial.C (-(if b then (AlgebraicData.b2 P : ℂ) else (AlgebraicData.b1 P : ℂ)))) := by
    apply Polynomial.funext
    intro z
    rw [finite_polynomial_at_pole]
    simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X]
    ring
  have hs := finite_residue_separation h b
  exact double_root_of_three_linear_values (by cases b <;> norm_num) hs.1 hs.2.1
    (Ne.symm hs.2.2) hp hc hd

#print axioms finite_residue_separation
#print axioms finite_multiple_residue_value
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked