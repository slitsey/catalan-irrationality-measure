module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Expressions

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Polynomial Complex Band

 theorem scalar_re_value {n : ℕ} (a : ComplexScalar n) (x : Fin n→ℝ) : a.re.eval x=(a.eval x).re := by simp [ComplexScalar.eval]

namespace AlgebraicFamily
variable {n : ℕ} (f : AlgebraicFamily n)
def numeratorAtExpression (q : Scalar n) : Scalar n := (numeratorExpression f.numerator (realScalar q)).re
def poleAtExpression (q : Scalar n) : Scalar n :=
  (ComplexScalar.mul (realScalar q) (headProductExpression f.heads (realScalar q))).re

def energyAtExpression (q : Scalar n) : Scalar n := .mul
  (.mul (.mul (f.poleAtExpression q) (f.poleAtExpression q)) (.add q (.const (-1))))
  (.add q (.const (-f.endpoint)))

def discriminantAtExpression (q : Scalar n) : Scalar n := .add
  (.mul (f.numeratorAtExpression q) (f.numeratorAtExpression q)) (.neg (f.energyAtExpression q))

 theorem numeratorAtExpression_value (q : Scalar n) (x : Fin n→ℝ) :
    (f.numeratorAtExpression q).eval x=(f.data x).N.eval (q.eval x) := by
  rw [numeratorAtExpression,scalar_re_value,numeratorExpression_value,realScalar_value,eval_real,Complex.ofReal_re]
  rfl

 theorem poleAtExpression_value (q : Scalar n) (x : Fin n→ℝ) :
    (f.poleAtExpression q).eval x=(f.data x).P.eval (q.eval x) := by
  have he : (ComplexScalar.mul (realScalar q) (headProductExpression f.heads (realScalar q))).eval x=
      CoverAux.eval (f.data x).P (q.eval x : ℂ) := by
    rw [ComplexScalar.eval_mul,realScalar_value,headProductExpression_value]
    simp [Data.P,data,eval_poles,List.map_map,Function.comp_def,realScalar_value]
  rw [poleAtExpression,scalar_re_value,he,eval_real,Complex.ofReal_re]

 theorem energyAtExpression_value (q : Scalar n) (x : Fin n→ℝ) :
    (f.energyAtExpression q).eval x=(f.data x).E.eval (q.eval x) := by
  change ((f.poleAtExpression q).eval x*(f.poleAtExpression q).eval x)*(q.eval x+(-1 : ℚ))*(q.eval x+((-f.endpoint : ℚ) : ℝ))=_
  rw [poleAtExpression_value]
  simp only [Data.E,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,data,Rat.cast_neg,Rat.cast_one]
  ring

 theorem discriminantAtExpression_value (q : Scalar n) (x : Fin n→ℝ) :
    (f.discriminantAtExpression q).eval x=(f.data x).N.eval (q.eval x)^2-(f.data x).E.eval (q.eval x) := by
  change (f.numeratorAtExpression q).eval x*(f.numeratorAtExpression q).eval x+ -(f.energyAtExpression q).eval x=_
  rw [numeratorAtExpression_value,energyAtExpression_value]
  ring
end AlgebraicFamily
#print axioms AlgebraicFamily.numeratorAtExpression_value
#print axioms AlgebraicFamily.poleAtExpression_value
#print axioms AlgebraicFamily.discriminantAtExpression_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

