module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarProgram

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial

theorem scalar_integer (bases : Powers) (x : ℂ) (n : ℤ) :
    (scalarOperations bases x).integer n=(n:ℂ) := by
  simp [Operations.integer,scalarOperations,Powers.value,GaussianInt.toComplex_def']

theorem scalar_pow (bases : Powers) (x a : ℂ) (n : ℕ) :
    (scalarOperations bases x).pow a n=a^n := by
  induction n with
  | zero => simp [Operations.pow,scalar_integer]
  | succ n ih => simpa only [Operations.pow,scalarOperations,pow_succ] using congrArg (fun b => b*a) ih

theorem scalar_addLists (bases : Powers) (x : ℂ) (p q : List ℂ) :
    hornerPolynomial (Program.addLists (scalarOperations bases x) p q)=hornerPolynomial p+hornerPolynomial q := by
  induction p generalizing q with
  | nil => simp [Program.addLists,hornerPolynomial]
  | cons a p ih =>
    cases q with
    | nil => simp [Program.addLists,hornerPolynomial]
    | cons b q =>
      simp only [Program.addLists,hornerPolynomial]
      rw [ih]
      change C (a+b)+X*(hornerPolynomial p+hornerPolynomial q)=_
      rw [map_add]
      ring

theorem scalar_scaleList (bases : Powers) (x a : ℂ) (p : List ℂ) :
    hornerPolynomial (Program.scaleList (scalarOperations bases x) a p)=C a*hornerPolynomial p := by
  induction p with
  | nil => simp [Program.scaleList,hornerPolynomial]
  | cons b p ih =>
    change C (a*b)+X*hornerPolynomial (Program.scaleList (scalarOperations bases x) a p)=_
    rw [ih,map_mul]
    simp only [hornerPolynomial]
    ring

theorem scalar_multiplyLists (bases : Powers) (x : ℂ) (p q : List ℂ) :
    hornerPolynomial (Program.multiplyLists (scalarOperations bases x) p q)=hornerPolynomial p*hornerPolynomial q := by
  induction p with
  | nil => simp [Program.multiplyLists,hornerPolynomial]
  | cons a p ih =>
    simp only [Program.multiplyLists,scalar_addLists,scalar_scaleList,hornerPolynomial,
      scalar_integer,Int.cast_zero,map_zero,zero_add,ih]
    ring

noncomputable def rowTaylor (ell : ℕ) (yw : ℂ) : List (List ℂ) → ℕ → ℂ[X]
  | [], _ => 0
  | row::rows,j =>
    if ell≤j then C ((Nat.choose j ell:ℂ)*yw^(j-ell))*hornerPolynomial row+rowTaylor ell yw rows (j+1)
    else rowTaylor ell yw rows (j+1)

theorem scalar_yTaylor (bases : Powers) (x yw : ℂ) (ell : ℕ) (rows : List (List ℂ)) (j : ℕ) :
    hornerPolynomial (Program.yTaylorCoefficients (scalarOperations bases x) ell yw rows j)=rowTaylor ell yw rows j := by
  induction rows generalizing j with
  | nil => simp [Program.yTaylorCoefficients,hornerPolynomial,rowTaylor]
  | cons row rows ih =>
    simp only [Program.yTaylorCoefficients,rowTaylor]
    split_ifs with hj
    · simp only [show (scalarOperations bases x).normalize=id from rfl,List.map_id]
      rw [scalar_addLists,scalar_scaleList,ih]
      change C ((scalarOperations bases x).integer (Nat.choose j ell)*(scalarOperations bases x).pow yw (j-ell))*
        hornerPolynomial row+_= _
      rw [scalar_integer,scalar_pow]
      simp only [Int.cast_natCast]
    · exact ih (j+1)

#print axioms scalar_yTaylor
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
