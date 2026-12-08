module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Family
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.NamedPoints

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Polynomial SolveAux
open Numbers.NamedPoints
open CatalanCore.Uniform.Decay.CurveSign

def adjacentSums {v : ℕ} (a : Scalar v) : List (Scalar v) → List (Scalar v)
  | [] => [a]
  | b::bs => .add a b::adjacentSums b bs

def timesXPlusOne {v : ℕ} : List (Scalar v) → List (Scalar v)
  | [] => []
  | a::as => a::adjacentSums a as

def addConstant {v : ℕ} (a : Scalar v) : List (Scalar v) → List (Scalar v)
  | [] => [a]
  | b::bs => .add a b::bs

def taylorAtOne {v : ℕ} : List (Scalar v) → List (Scalar v)
  | [] => []
  | a::as => addConstant a (timesXPlusOne (taylorAtOne as))

theorem adjacentSums_polynomial {v : ℕ} (a : Scalar v) (as : List (Scalar v)) (x : Fin v→ℝ) :
    scalarPolynomial (adjacentSums a as) x=C (a.eval x)+(X+C 1)*scalarPolynomial as x := by
  induction as generalizing a with
  | nil => simp [adjacentSums,scalarPolynomial]
  | cons b bs ih =>
    simp only [adjacentSums,scalarPolynomial,Scalar.eval,Expr.value]
    rw [ih]
    simp only [Scalar.eval,Expr.value,Polynomial.C_add,Polynomial.C_1]
    ring

theorem timesXPlusOne_polynomial {v : ℕ} (as : List (Scalar v)) (x : Fin v→ℝ) :
    scalarPolynomial (timesXPlusOne as) x=(X+C 1)*scalarPolynomial as x := by
  cases as with
  | nil => simp [timesXPlusOne,scalarPolynomial]
  | cons a as =>
    simp only [timesXPlusOne,scalarPolynomial]
    rw [adjacentSums_polynomial]
    simp only [Polynomial.C_1]
    ring

theorem addConstant_polynomial {v : ℕ} (a : Scalar v) (as : List (Scalar v)) (x : Fin v→ℝ) :
    scalarPolynomial (addConstant a as) x=C (a.eval x)+scalarPolynomial as x := by
  cases as with
  | nil => simp [addConstant,scalarPolynomial]
  | cons b bs => simp [addConstant,scalarPolynomial,Scalar.eval,Expr.value]; ring

theorem taylorAtOne_polynomial {v : ℕ} (as : List (Scalar v)) (x : Fin v→ℝ) :
    (scalarPolynomial as x).comp (X+C 1)=scalarPolynomial (taylorAtOne as) x := by
  induction as with
  | nil => simp [scalarPolynomial,taylorAtOne]
  | cons a as ih =>
    rw [taylorAtOne,addConstant_polynomial,timesXPlusOne_polynomial,← ih]
    simp only [scalarPolynomial,Polynomial.add_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp]

theorem scalarPolynomial_coefficients {v : ℕ} (as : List (Scalar v)) (x : Fin v→ℝ) :
    scalarPolynomial as x=coefficientPolynomial (as.map (fun a => a.eval x)) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [scalarPolynomial,List.map_cons,coefficientPolynomial,ih]

def intervalBall (b : RatInterval) : Row2.Value.Ball := ⟨(b.lo+b.hi)/2,(b.hi-b.lo)/2⟩

theorem intervalBall_holds {b : RatInterval} {y : ℝ} (hy : b.Contains y) : (intervalBall b).Holds y := by
  change |y-(((b.lo+b.hi)/2 : ℚ) : ℝ)|≤(((b.hi-b.lo)/2 : ℚ) : ℝ)
  rw [abs_le]
  push_cast
  constructor <;> linarith [hy.1,hy.2]

def taylorBoxes {v : ℕ} (as : List (Scalar v)) (lo hi : Fin v→ℚ) : List Row2.Value.Ball :=
  (taylorAtOne as).map (fun a => intervalBall (a.enclosure lo hi).value)

theorem taylorBoxes_holds {v : ℕ} (as : List (Scalar v)) (lo hi : Fin v→ℚ) {x : Fin v→ℝ}
    (hx : InBox lo hi x) : List.Forall₂ (fun b c => b.Holds c) (taylorBoxes as lo hi)
      ((taylorAtOne as).map (fun a => a.eval x)) := by
  unfold taylorBoxes
  induction taylorAtOne as with
  | nil => exact List.Forall₂.nil
  | cons a as ih => exact List.Forall₂.cons (intervalBall_holds (a.enclosure_contains lo hi hx).1) ih

#print axioms taylorAtOne_polynomial
#print axioms taylorBoxes_holds

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
