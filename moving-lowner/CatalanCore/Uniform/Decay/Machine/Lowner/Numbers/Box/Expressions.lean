module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.RealScalar

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Polynomial Complex
open scoped ComplexConjugate

def scalarConj {n : ℕ} (a : ComplexScalar n) : ComplexScalar n := ⟨a.re,.neg a.im⟩
 theorem scalarConj_value {n : ℕ} (a : ComplexScalar n) (x : Fin n→ℝ) :
    (scalarConj a).eval x=conj (a.eval x) := by
  simp [scalarConj,ComplexScalar.eval,Scalar.eval,Expr.value]

 theorem scalar_im_value {n : ℕ} (a : ComplexScalar n) (x : Fin n→ℝ) :
    a.im.eval x=(a.eval x).im := by simp [ComplexScalar.eval]

def complexPower {n : ℕ} (a : ComplexScalar n) : ℕ→ComplexScalar n
  | 0 => .constant 1 0
  | k+1 => .mul (complexPower a k) a
 theorem complexPower_value {n : ℕ} (a : ComplexScalar n) (k : ℕ) (x : Fin n→ℝ) :
    (complexPower a k).eval x=(a.eval x)^k := by
  induction k with
  | zero => simp [complexPower]
  | succ k ih => simp only [complexPower,ComplexScalar.eval_mul,ih,pow_succ]

def numeratorExpression {n : ℕ} : List (Scalar n)→ComplexScalar n→ComplexScalar n
  | [],_ => .zero
  | a::cs,z => .add (realScalar a) (.mul z (numeratorExpression cs z))
 theorem numeratorExpression_value {n : ℕ} (cs : List (Scalar n)) (z : ComplexScalar n) (x : Fin n→ℝ) :
    (numeratorExpression cs z).eval x=CoverAux.eval (scalarPolynomial cs x) (z.eval x) := by
  induction cs with
  | nil => simp [numeratorExpression,scalarPolynomial,CoverAux.eval]
  | cons a cs ih =>
    simp only [numeratorExpression,ComplexScalar.eval_add,realScalar_value,ComplexScalar.eval_mul,ih,
      scalarPolynomial,CoverAux.eval_add,CoverAux.eval_C,CoverAux.eval_mul,CoverAux.eval_X]

def headProductExpression {n : ℕ} : List (ℚ×ℕ)→ComplexScalar n→ComplexScalar n
  | [],_ => .constant 1 0
  | h::hs,z => .mul (complexPower (.sub z (.constant h.1 0)) h.2) (headProductExpression hs z)
 theorem headProductExpression_value {n : ℕ} (hs : List (ℚ×ℕ)) (z : ComplexScalar n) (x : Fin n→ℝ) :
    (headProductExpression hs z).eval x=(hs.map (fun h=>(z.eval x-(h.1 : ℂ))^h.2)).prod := by
  induction hs with
  | nil => simp [headProductExpression]
  | cons h hs ih =>
    simp only [headProductExpression,ComplexScalar.eval_mul,complexPower_value,ComplexScalar.eval_sub,
      ComplexScalar.eval_constant,List.map_cons,List.prod_cons,ih,Rat.cast_zero,zero_mul,add_zero]

namespace AlgebraicFamily
variable {n : ℕ} (f : AlgebraicFamily n)
def tipExpression : ComplexScalar n := ⟨f.xi,f.eta⟩
def poleExpression : ComplexScalar n := .mul f.tipExpression (headProductExpression f.heads f.tipExpression)
def tipMarkExpression : Scalar n := (ComplexScalar.mul (numeratorExpression f.numerator f.tipExpression) (scalarConj f.poleExpression)).im

 theorem tipExpression_value (x : Fin n→ℝ) : f.tipExpression.eval x=(f.data x).z I := by
  simp only [tipExpression,ComplexScalar.eval,Data.z_I,data]

 theorem poleExpression_value (x : Fin n→ℝ) :
    f.poleExpression.eval x=CoverAux.eval (f.data x).P ((f.data x).z I) := by
  rw [poleExpression,ComplexScalar.eval_mul,headProductExpression_value,tipExpression_value]
  simp [Data.P,data,eval_poles,List.map_map,Function.comp_def]

 theorem tipMarkExpression_value (x : Fin n→ℝ) : f.tipMarkExpression.eval x=
    (CoverAux.eval (f.data x).N ((f.data x).z I)*conj (CoverAux.eval (f.data x).P ((f.data x).z I))).im := by
  rw [tipMarkExpression,scalar_im_value,ComplexScalar.eval_mul,numeratorExpression_value,
    scalarConj_value,tipExpression_value,poleExpression_value]
  rfl
end AlgebraicFamily
#print axioms AlgebraicFamily.tipMarkExpression_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box


