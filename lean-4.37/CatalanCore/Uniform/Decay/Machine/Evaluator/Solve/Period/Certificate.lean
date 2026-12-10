module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Family

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open CatalanCore.Uniform.Decay.CurveSign

structure Certificate (n : ℕ) where
  tlo : ℚ
  thi : ℚ
  wide : Box n
  left : Box n
  right : Box n
  leftValue : RatInterval
  rightValue : RatInterval

def Certificate.check {n : ℕ} (C : Certificate n) (e : Fin n → Scalar (n+1)) : Bool :=
  decide (C.tlo≤C.thi) && C.wide.check e C.tlo C.thi &&
    C.left.check e C.tlo C.tlo && C.right.check e C.thi C.thi &&
    C.left.inside C.wide && C.right.inside C.wide &&
    decide ((C.leftValue.hi<0 ∧ 0<C.rightValue.lo) ∨ (C.rightValue.hi<0 ∧ 0<C.leftValue.lo))

theorem Certificate.check_spec {n : ℕ} (C : Certificate n) (e : Fin n → Scalar (n+1)) (h : C.check e=true) :
    C.tlo≤C.thi ∧ C.wide.check e C.tlo C.thi=true ∧
    C.left.check e C.tlo C.tlo=true ∧ C.right.check e C.thi C.thi=true ∧
    C.left.inside C.wide=true ∧ C.right.inside C.wide=true ∧
    ((C.leftValue.hi<0 ∧ 0<C.rightValue.lo) ∨ (C.rightValue.hi<0 ∧ 0<C.leftValue.lo)) := by
  simpa only [Certificate.check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

#print axioms Certificate.check_spec
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period
