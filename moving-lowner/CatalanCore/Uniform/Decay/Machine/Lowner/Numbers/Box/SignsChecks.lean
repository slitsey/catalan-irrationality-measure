module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsExpressions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsFactors
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux
open CatalanCore.Uniform.Decay.CurveSign

def signRelation (positive : Bool) : Relation := if positive then .positive else .negative
noncomputable def SignHolds (positive : Bool) (x : ℝ) : Prop := if positive then 0<x else x<0
 theorem signRelation_holds (b : Bool) (x : ℝ) : (signRelation b).Holds x ↔ SignHolds b x := by cases b <;> rfl
 theorem sign_of_positive_factor {m v w : ℝ} (hm : 0<m) (he : v=m*w) (b : Bool)
    (hw : SignHolds b w) : SignHolds b v := by
  cases b with
  | false => change w<0 at hw; change v<0; rw [he]; exact mul_neg_of_pos_of_neg hm hw
  | true => change 0<w at hw; change 0<v; rw [he]; exact mul_pos hm hw

def chargeExpression {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs : List Bool) : Scalar n :=
  .mul (.mul (polynomialExpression f.numerator t) (hExpression f t)) (.const (rootUnit bs).1)
def sineExpression {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs ps : List Bool) (k : ℤ) : Scalar n :=
  .mul (.const ((-1 : ℚ)^k*(rootUnit bs).2*(rootUnit ps).1)) (.mul (hExpression f t) (pExpression f t))
def parityExpression {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (ps : List Bool) (k : ℤ) : Scalar n :=
  .mul (.const ((-1 : ℚ)^k*(rootUnit ps).1)) (.mul (polynomialExpression f.numerator t) (pExpression f t))

 theorem chargeExpression_value {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs : List Bool) (x : Fin n→ℝ) :
    (chargeExpression f t bs).eval x=(f.data x).N.eval (t.eval x)*(f.data x).H.eval (t.eval x)*(rootUnit bs).1 := by
  change (polynomialExpression f.numerator t).eval x*(hExpression f t).eval x*((rootUnit bs).1 : ℝ)=_
  rw [polynomialExpression_value,hExpression_value]
  rfl
 theorem sineExpression_value {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs ps : List Bool) (k : ℤ) (x : Fin n→ℝ) :
    (sineExpression f t bs ps k).eval x=
      (-1 : ℝ)^k*(f.data x).H.eval (t.eval x)*(f.data x).P.eval (t.eval x)*(rootUnit bs).2*(rootUnit ps).1 := by
  change (((-1 : ℚ)^k*(rootUnit bs).2*(rootUnit ps).1 : ℚ) : ℝ)*((hExpression f t).eval x*(pExpression f t).eval x)=_
  rw [hExpression_value,pExpression_value]
  push_cast
  dsimp only [AlgebraicFamily.data]
  ring
 theorem parityExpression_value {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (ps : List Bool) (k : ℤ) (x : Fin n→ℝ) :
    (parityExpression f t ps k).eval x=
      (-1 : ℝ)^k*(f.data x).N.eval (t.eval x)*(f.data x).P.eval (t.eval x)*(rootUnit ps).1 := by
  change (((-1 : ℚ)^k*(rootUnit ps).1 : ℚ) : ℝ)*((polynomialExpression f.numerator t).eval x*(pExpression f t).eval x)=_
  rw [polynomialExpression_value,pExpression_value]
  push_cast
  dsimp only [AlgebraicFamily.data]
  ring

 def chargeCheck {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs : List Bool) (positive : Bool)
    (lo hi : Fin n→ℚ) : Bool := rootCheck t f.coordinates.rootExpressions bs lo hi &&
      scalarCheck (signRelation positive) (chargeExpression f t bs) lo hi
 theorem chargeCheck_sound {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs : List Bool) (positive : Bool)
    (lo hi : Fin n→ℚ) {x : Fin n→ℝ} (hx : InBox lo hi x) (ha : (f.data x).Admissible)
    (hc : chargeCheck f t bs positive lo hi=true) :
    SignHolds positive (NumbersAlgebra.PhaseChain.chargeProduct (f.data x) (t.eval x)) := by
  have hh : rootCheck t f.coordinates.rootExpressions bs lo hi=true ∧
      scalarCheck (signRelation positive) (chargeExpression f t bs) lo hi=true := by
    simpa only [chargeCheck,Bool.and_eq_true] using hc
  have hr := rootCheck_sound t f.coordinates.rootExpressions bs lo hi hx hh.1
  rw [f.coordinates.rootExpressions_value x] at hr
  obtain ⟨m,hm,he⟩ := charge_factor (f.data x) ha.A_pos ha.η_pos hr
  apply sign_of_positive_factor hm he positive
  have hs := scalarCheck_sound (signRelation positive) (chargeExpression f t bs) lo hi hx hh.2
  rw [chargeExpression_value] at hs
  exact (signRelation_holds positive _).mp hs

 def sineCheck {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs ps : List Bool) (k : ℤ)
    (positive : Bool) (lo hi : Fin n→ℚ) : Bool :=
  rootCheck t f.coordinates.rootExpressions bs lo hi && rootCheck t [.const 1,.const f.endpoint] ps lo hi &&
    decide ((rootUnit ps).2=0) && scalarCheck .nonzero (pExpression f t) lo hi &&
    scalarCheck (signRelation positive) (sineExpression f t bs ps k) lo hi
 theorem sineCheck_sound {n : ℕ} (f : AlgebraicFamily n) (t : Scalar n) (bs ps : List Bool) (k : ℤ)
    (positive : Bool) (lo hi : Fin n→ℚ) {x : Fin n→ℝ} (hx : InBox lo hi x)
    (ha : (f.data x).Admissible) (hc : sineCheck f t bs ps k positive lo hi=true) :
    SignHolds positive (NumbersAlgebra.PhaseChain.algebraicSine (f.data x) k (t.eval x)) := by
  rcases (by simpa only [sineCheck,Bool.and_eq_true] using hc) with ⟨⟨⟨⟨hr,hp⟩,hz⟩,hP⟩,hs⟩
  have hroots := rootCheck_sound t f.coordinates.rootExpressions bs lo hi hx hr
  rw [f.coordinates.rootExpressions_value x] at hroots
  have hnodes : RootOrder (t.eval x) [1,(f.data x).e] ps := by
    simpa only [List.map_cons,List.map_nil,Scalar.eval,Expr.value,Rat.cast_one,AlgebraicFamily.data] using
      rootCheck_sound t [.const 1,.const f.endpoint] ps lo hi hx hp
  have hPN := scalarCheck_sound .nonzero (pExpression f t) lo hi hx hP
  rw [pExpression_value] at hPN
  obtain ⟨m,hm,he⟩ := sine_factor (f.data x) ha.A_pos ha.η_pos hroots hnodes hPN (of_decide_eq_true hz) k
  apply sign_of_positive_factor hm he positive
  have hsig := scalarCheck_sound (signRelation positive) (sineExpression f t bs ps k) lo hi hx hs
  rw [sineExpression_value] at hsig
  exact (signRelation_holds positive _).mp hsig
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.chargeCheck_sound
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.sineCheck_sound
