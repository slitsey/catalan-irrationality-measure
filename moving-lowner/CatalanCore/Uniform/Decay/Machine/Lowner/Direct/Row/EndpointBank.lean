module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.EndpointSyntax
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class

def bankExpression {n : ℕ} (f : AlgebraicFamily n) : Scalar n :=
  if f.coordinates.oldBand && f.coordinates.selectedRight then
    .mul f.coordinates.oldR (.const (1/2))
  else .add f.coordinates.oldLeft (.const (-1))

def bankCheck {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (f : AlgebraicFamily n) (c : EndpointCode D leaves J) : Bool :=
  Signs.expressionEq c.bankCut (bankExpression f)

theorem bankExpression_value {n : ℕ} {D : ClassDRationalDesign} (f : AlgebraicFamily n)
    (N : Numbers D) (x : Fin n → ℝ) (hm : Phase.Matches f N.toNumbersAlgebra x) :
    N.bankCut = (bankExpression f).eval x := by
  cases hb : f.coordinates.oldBand with
  | false =>
    have hn : N.oldBand=false := hm.oldBand.trans hb
    simp only [Numbers.bankCut,hn,Bool.false_eq_true,false_and,ite_false]
    rw [hm.old]
    simp [bankExpression,hb,CoordinateLayout.old,Scalar.eval,Expr.value,sub_eq_add_neg]
  | true =>
    have hn : N.oldBand=true := hm.oldBand.trans hb
    cases hs : f.coordinates.selectedRight with
    | true =>
      have hj : N.J=N.old.2 := by
        rw [hm.J,hm.old]
        simp only [CoordinateLayout.J,hs,ite_true]
      simp only [Numbers.bankCut,hn,hj,and_self,ite_true]
      rw [hm.old]
      simp [bankExpression,hb,hs,CoordinateLayout.old,Scalar.eval,Expr.value,div_eq_mul_inv]
    | false =>
      have hj : N.J=N.old.1 := by
        rw [hm.J,hm.old]
        simp only [CoordinateLayout.J,hs,Bool.false_eq_true,ite_false]
      have hne : N.J ≠ N.old.2 := by rw [hj]; exact ne_of_lt (N.old_simple hn)
      simp only [Numbers.bankCut,hn,hne,and_false,ite_false]
      rw [hm.old]
      simp [bankExpression,hb,hs,CoordinateLayout.old,Scalar.eval,Expr.value,sub_eq_add_neg]

theorem bank_sound {n : ℕ} {D : ClassDRationalDesign} {leaves : List (ValueLeaf n)} {J : Scalar n}
    (f : AlgebraicFamily n) (c : EndpointCode D leaves J) (N : Numbers D) (x : Fin n → ℝ)
    (hm : Phase.Matches f N.toNumbersAlgebra x) (hc : bankCheck f c=true) :
    N.bankCut=c.bankCut.eval x := by
  rw [Signs.expressionEq_sound hc]
  exact bankExpression_value f N x hm
#print axioms bank_sound
end CatalanCore.Uniform.Decay.Machine.Direct.EndpointSyntax
