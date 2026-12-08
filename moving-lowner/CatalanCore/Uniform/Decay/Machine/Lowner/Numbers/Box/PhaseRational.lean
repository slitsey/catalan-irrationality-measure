module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Family

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Polynomial

def qadd : List ℚ → List ℚ → List ℚ
  | [],q => q
  | p,[] => p
  | a::as,b::bs => (a+b)::qadd as bs

def qscale (a : ℚ) (p : List ℚ) : List ℚ := p.map (fun b => a*b)

def qmul : List ℚ → List ℚ → List ℚ
  | [],_ => []
  | a::as,q => qadd (qscale a q) (0::qmul as q)

def qpow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n+1 => qmul (qpow p n) p

def qprod : List (List ℚ) → List ℚ
  | [] => [1]
  | p::ps => qmul p (qprod ps)

def qeval : List ℚ → ℚ → ℚ
  | [],_ => 0
  | a::as,x => a+x*qeval as x

noncomputable def qPolynomial : List ℚ → Polynomial ℝ
  | [] => 0
  | a::as => C (a : ℝ)+X*qPolynomial as

theorem qadd_polynomial (p q : List ℚ) : qPolynomial (qadd p q)=qPolynomial p+qPolynomial q := by
  induction p generalizing q with
  | nil => simp [qadd,qPolynomial]
  | cons a as ih =>
    cases q with
    | nil => simp [qadd,qPolynomial]
    | cons b bs =>
      simp only [qadd,qPolynomial,Rat.cast_add,Polynomial.C_add]
      rw [ih]
      ring

theorem qscale_polynomial (a : ℚ) (p : List ℚ) : qPolynomial (qscale a p)=C (a : ℝ)*qPolynomial p := by
  induction p with
  | nil => simp [qscale,qPolynomial]
  | cons b bs ih =>
    simp only [qscale,List.map_cons,qPolynomial,Rat.cast_mul,Polynomial.C_mul]
    change C (a : ℝ)*C (b : ℝ)+X*qPolynomial (qscale a bs)=_
    rw [ih]
    ring

theorem qmul_polynomial (p q : List ℚ) : qPolynomial (qmul p q)=qPolynomial p*qPolynomial q := by
  induction p with
  | nil => simp [qmul,qPolynomial]
  | cons a as ih =>
    rw [qmul,qadd_polynomial,qscale_polynomial]
    simp only [qPolynomial,Rat.cast_zero,Polynomial.C_0,zero_add]
    rw [ih]
    ring

theorem qpow_polynomial (p : List ℚ) (n : ℕ) : qPolynomial (qpow p n)=(qPolynomial p)^n := by
  induction n with
  | zero => simp [qpow,qPolynomial]
  | succ n ih => rw [qpow,qmul_polynomial,ih,pow_succ]

theorem qprod_polynomial (ps : List (List ℚ)) : qPolynomial (qprod ps)=(ps.map qPolynomial).prod := by
  induction ps with
  | nil => simp [qprod,qPolynomial]
  | cons p ps ih => simp only [qprod,qmul_polynomial,List.map_cons,List.prod_cons,ih]

theorem qeval_cast (p : List ℚ) (x : ℚ) : ((qeval p x : ℚ) : ℝ)=(qPolynomial p).eval (x : ℝ) := by
  induction p with
  | nil => simp [qeval,qPolynomial]
  | cons a as ih =>
    simp only [qeval,qPolynomial,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
    push_cast
    rw [ih]

theorem qlinear_polynomial (a : ℚ) : qPolynomial [-a,1]=(X-C (a : ℝ)) := by
  simp [qPolynomial,sub_eq_add_neg]
  ring

#print axioms qmul_polynomial
#print axioms qeval_cast

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
