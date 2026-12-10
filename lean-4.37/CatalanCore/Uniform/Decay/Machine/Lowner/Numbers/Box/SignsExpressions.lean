module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsRadicals
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux
open CatalanCore.Uniform.Decay.CurveSign

 def scalarCheck {n : ℕ} (r : Relation) (e : Scalar n) (lo hi : Fin n→ℚ) : Bool :=
  r.check (e.enclosure lo hi).value
 theorem scalarCheck_sound {n : ℕ} (r : Relation) (e : Scalar n) (lo hi : Fin n→ℚ)
    {x : Fin n→ℝ} (hx : InBox lo hi x) (hc : scalarCheck r e lo hi=true) : r.Holds (e.eval x) :=
  r.check_sound _ (e.enclosure_contains lo hi hx).1 hc

def productExpression {n : ℕ} : List (Scalar n) → Scalar n
  | [] => .const 1
  | a::as => .mul a (productExpression as)
 theorem productExpression_value {n : ℕ} (as : List (Scalar n)) (x : Fin n→ℝ) :
    (productExpression as).eval x=(as.map (fun a => a.eval x)).prod := by
  induction as with
  | nil => simp [productExpression,Scalar.eval,Expr.value]
  | cons a as ih => simpa only [productExpression,Scalar.eval,Expr.value,List.map_cons,List.prod_cons] using congrArg (fun u => a.eval x*u) ih

def powerExpression {n : ℕ} (a : Scalar n) : ℕ → Scalar n
  | 0 => .const 1
  | k+1 => .mul (powerExpression a k) a
 theorem powerExpression_value {n : ℕ} (a : Scalar n) (k : ℕ) (x : Fin n→ℝ) :
    (powerExpression a k).eval x=(a.eval x)^k := by
  induction k with
  | zero => simp [powerExpression,Scalar.eval,Expr.value]
  | succ k ih => simpa only [powerExpression,Scalar.eval,Expr.value,pow_succ] using congrArg (fun u => u*a.eval x) ih

def polynomialExpression {n : ℕ} : List (Scalar n) → Scalar n → Scalar n
  | [],_ => .const 0
  | c::cs,t => .add c (.mul t (polynomialExpression cs t))
 theorem polynomialExpression_value {n : ℕ} (cs : List (Scalar n)) (t : Scalar n) (x : Fin n→ℝ) :
    (polynomialExpression cs t).eval x=(scalarPolynomial cs x).eval (t.eval x) := by
  induction cs with
  | nil => simp [polynomialExpression,scalarPolynomial,Scalar.eval,Expr.value]
  | cons c cs ih => simpa only [polynomialExpression,Scalar.eval,Expr.value,scalarPolynomial,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X] using congrArg (fun u => c.eval x+t.eval x*u) ih

def hExpression {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) : Scalar n :=
  productExpression (f.hRoots.map (fun r => .add t (.neg r)))
def pExpression {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) : Scalar n :=
  .mul t (productExpression (f.heads.map (fun h => powerExpression (.add t (.const (-h.1))) h.2)))
 theorem hExpression_value {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (x : Fin n→ℝ) :
    (hExpression f t).eval x=(f.data x).H.eval (t.eval x) := by
  rw [hExpression,productExpression_value]
  simp [Polynomial.eval_list_prod,sub_eq_add_neg,AlgebraicFamily.data,branches,List.map_map,Function.comp_def,Scalar.eval,Expr.value]
 theorem pExpression_value {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (x : Fin n→ℝ) :
    (pExpression f t).eval x=(f.data x).P.eval (t.eval x) := by
  change t.eval x*(productExpression (f.heads.map (fun h => powerExpression (.add t (.const (-h.1))) h.2))).eval x=_
  rw [productExpression_value]
  simp only [List.map_map,Function.comp_def,powerExpression_value]
  simp [Polynomial.eval_list_prod,sub_eq_add_neg,AlgebraicFamily.data,Data.P,poles,List.map_map,Function.comp_def,Scalar.eval,Expr.value]

 def rootCheck {n : ℕ} (t : Scalar n) : List (Scalar n) → List Bool → (Fin n→ℚ) → (Fin n→ℚ) → Bool
  | [],[],_,_ => true
  | r::rs,b::bs,lo,hi =>
    scalarCheck .positive (if b then .add r (.neg t) else .add t (.neg r)) lo hi && rootCheck t rs bs lo hi
  | _,_,_,_ => false
 theorem rootCheck_sound {n : ℕ} (t : Scalar n) (rs : List (Scalar n)) (bs : List Bool)
    (lo hi : Fin n→ℚ) {x : Fin n→ℝ} (hx : InBox lo hi x) (hc : rootCheck t rs bs lo hi=true) :
    RootOrder (t.eval x) (rs.map (fun r => r.eval x)) bs := by
  induction rs generalizing bs with
  | nil => cases bs <;> simp_all [rootCheck,RootOrder]
  | cons r rs ih =>
    cases bs with
    | nil => simp [rootCheck] at hc
    | cons b bs =>
      have hh : scalarCheck .positive (if b then .add r (.neg t) else .add t (.neg r)) lo hi=true ∧
          rootCheck t rs bs lo hi=true := by simpa only [rootCheck,Bool.and_eq_true] using hc
      apply List.Forall₂.cons _ (ih bs hh.2)
      have h := scalarCheck_sound .positive (if b then .add r (.neg t) else .add t (.neg r)) lo hi hx hh.1
      cases b with
      | false =>
        change 0<t.eval x+ -r.eval x at h
        change r.eval x<t.eval x
        linarith
      | true =>
        change 0<r.eval x+ -t.eval x at h
        change t.eval x<r.eval x
        linarith
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.rootCheck_sound
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.polynomialExpression_value
