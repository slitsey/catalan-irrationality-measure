module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ChebyshevPowerSound
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial

def rollingPair : List ℤ → ℤ → ℤ → ℤ×ℤ
  | [],a,b => (a,b)
  | q::qs,_,b => rollingPair qs b q

theorem rollingPair_append (xs ys : List ℤ) (a b : ℤ) :
    rollingPair (xs++ys) a b=rollingPair ys (rollingPair xs a b).1 (rollingPair xs a b).2 := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => exact ih b x

theorem divideSquareMinusOne_length (cs : List ℤ) (a b : ℤ) :
    (divideSquareMinusOne cs a b).length=cs.length := by
  induction cs generalizing a b with
  | nil => rfl
  | cons c cs ih => simp only [divideSquareMinusOne,List.length_cons,ih]

theorem division_polynomial (cs : List ℤ) (a b : ℤ) :
    let qs := divideSquareMinusOne cs a b
    hornerPolynomial cs-(X^2-1)*hornerPolynomial qs=
      C a+X*C b-X^cs.length*(C (rollingPair qs a b).1+X*C (rollingPair qs a b).2) := by
  induction cs generalizing a b with
  | nil => simp [divideSquareMinusOne,hornerPolynomial,rollingPair]
  | cons c cs ih =>
    dsimp only [divideSquareMinusOne,rollingPair]
    have hh := ih b (a-c)
    dsimp only at hh
    simp only [hornerPolynomial,List.length_cons,pow_succ,map_sub]
    simp only [map_sub] at hh
    linear_combination X*hh

theorem hornerPolynomial_append_int (cs ds : List ℤ) :
    hornerPolynomial (cs++ds)=hornerPolynomial cs+X^cs.length*hornerPolynomial ds := by
  induction cs with
  | nil => simp [hornerPolynomial]
  | cons c cs ih => simp only [List.cons_append,hornerPolynomial,ih,List.length_cons,pow_succ]; ring

theorem division_exact (cs : List ℤ)
    (hz : (divideSquareMinusOne cs 0 0).drop (cs.length-2)=[0,0]) :
    hornerPolynomial cs=(X^2-1)*hornerPolynomial
      ((divideSquareMinusOne cs 0 0).take (cs.length-2)) := by
  let qs := divideSquareMinusOne cs 0 0
  have hsplit : qs=qs.take (cs.length-2)++[0,0] := by
    rw [← hz,List.take_append_drop]
  have hr : rollingPair qs 0 0=(0,0) := by
    rw [hsplit,rollingPair_append]
    rfl
  have hh := division_polynomial cs 0 0
  change hornerPolynomial cs-(X^2-1)*hornerPolynomial qs=_ at hh
  rw [hr,hsplit,hornerPolynomial_append_int] at hh
  simpa [hornerPolynomial] using sub_eq_zero.mp (by simpa [hornerPolynomial] using hh)

theorem skewCoefficients_length (pole : ℕ) (cs : List ℤ) (j : ℕ) :
    (skewCoefficients pole cs j).length=cs.length := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih => simp only [skewCoefficients,List.length_cons,ih]

theorem skewCoefficients_polynomial (pole : ℕ) (cs : List ℤ) (j : ℕ) :
    hornerPolynomial (skewCoefficients pole cs j)=
      X*(hornerPolynomial cs).derivative+C ((j:ℤ)-(pole:ℤ))*hornerPolynomial cs := by
  induction cs generalizing j with
  | nil => simp [skewCoefficients,hornerPolynomial]
  | cons c cs ih =>
    simp only [skewCoefficients,hornerPolynomial,ih,derivative_add,derivative_C,
      derivative_mul,derivative_X,zero_add,one_mul,map_mul,Nat.cast_add,Nat.cast_one,
      map_sub,map_add,map_one]
    ring

theorem checked_skew_division (pole : ℕ) (cs : List ℤ)
    (hz : (divideSquareMinusOne (skewCoefficients pole cs 0) 0 0).drop (cs.length-2)=[0,0]) :
    X*(hornerPolynomial cs).derivative-C (pole:ℤ)*hornerPolynomial cs=
      (X^2-1)*hornerPolynomial
        ((divideSquareMinusOne (skewCoefficients pole cs 0) 0 0).take (cs.length-2)) := by
  have hh := division_exact (skewCoefficients pole cs 0)
  rw [skewCoefficients_length] at hh
  have hq := hh hz
  rw [skewCoefficients_polynomial] at hq
  convert hq using 1 <;> norm_num <;> ring

#print axioms checked_skew_division
#print axioms division_exact
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
