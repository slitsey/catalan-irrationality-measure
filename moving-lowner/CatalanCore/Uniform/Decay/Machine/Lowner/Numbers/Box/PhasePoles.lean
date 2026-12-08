module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseRational

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Polynomial CoverAux

def rationalP {v : ℕ} (f : AlgebraicFamily v) : List ℚ :=
  qmul [0,1] (qprod (f.heads.map (fun h => qpow [-h.1,1] h.2)))

def rationalE {v : ℕ} (f : AlgebraicFamily v) : List ℚ :=
  qmul (qmul (qpow (rationalP f) 2) [-1,1]) [-f.endpoint,1]

theorem rationalP_map {v : ℕ} (f : AlgebraicFamily v) (x : Fin v→ℝ) :
    qPolynomial (rationalP f)=(f.data x).P := by
  simp [rationalP,qmul_polynomial,qprod_polynomial,qpow_polynomial,qlinear_polynomial,
    qPolynomial,AlgebraicFamily.data,Data.P,poles,List.map_map,Function.comp_def,sub_eq_add_neg,add_comm]

theorem rationalE_map {v : ℕ} (f : AlgebraicFamily v) (x : Fin v→ℝ) :
    qPolynomial (rationalE f)=(f.data x).E := by
  rw [rationalE,qmul_polynomial,qmul_polynomial,qpow_polynomial,rationalP_map f x,
    qlinear_polynomial,qlinear_polynomial]
  simp only [Rat.cast_one,Data.E,AlgebraicFamily.data]

def factorCheck {v : ℕ} (f : AlgebraicFamily v) (a : ℚ) (m : ℕ) (R : List ℚ) : Bool :=
  decide (rationalE f=qmul (qpow [-a,1] m) R ∧ qeval R a≠0)

theorem factorCheck_sound {v : ℕ} (f : AlgebraicFamily v) (a : ℚ) (m : ℕ) (R : List ℚ)
    (x : Fin v→ℝ) (hc : factorCheck f a m R=true) :
    (f.data x).E=(X-C (a : ℝ))^m*qPolynomial R ∧
      (qPolynomial R).eval (a : ℝ)≠0 := by
  have hh : rationalE f=qmul (qpow [-a,1] m) R ∧ qeval R a≠0 := of_decide_eq_true hc
  constructor
  · rw [← rationalE_map f x,hh.1,qmul_polynomial,qpow_polynomial,qlinear_polynomial]
  · rw [← qeval_cast]
    exact_mod_cast hh.2

#print axioms factorCheck_sound

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
