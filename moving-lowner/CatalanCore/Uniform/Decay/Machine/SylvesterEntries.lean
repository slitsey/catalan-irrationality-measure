module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!# Entry formulas for Mathlib's `Polynomial.sylvester` and `Polynomial.sylvesterDeriv` (DF05 pw-cluster)

Entries as functions on `ℕ × ℕ`, so that a division-free determinant over raw closed-form
polynomials can be compared with `Polynomial.resultant` and `Polynomial.discr`.
-/
namespace CatalanCore.Uniform.Decay.Machine.SylvesterEntries

open Polynomial

/-- Entry `(i, j)` of `Polynomial.sylvester f g m k`, for coefficient functions `a` (of `f`) and `b` (of `g`). -/
def sylC {R : Type*} [Zero R] (a b : ℕ → R) (m k i j : ℕ) : R :=
  if j < m then (if j ≤ i ∧ i ≤ j + k then b (i - j) else 0)
  else if (j - m) ≤ i ∧ i ≤ (j - m) + m then a (i - (j - m)) else 0

theorem sylvester_eq {R : Type*} [Semiring R] (f g : R[X]) (m k : ℕ) :
    Polynomial.sylvester f g m k =
      Matrix.of fun (i j : Fin (m + k)) => sylC f.coeff g.coeff m k i j := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    have h1 : (j : ℕ) < m := j.2
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, sylC, h1, if_true,
      Fin.val_castAdd, Set.mem_Icc]
  | right j =>
    have h1 : ¬ (m + (j : ℕ) < m) := by omega
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, sylC, h1, if_false,
      Fin.val_natAdd, Set.mem_Icc, Nat.add_sub_cancel_left]

/-- Entry `(i, j)` of `Polynomial.sylvesterDeriv f`, `D = f.natDegree`. -/
noncomputable def sdC (f : Polynomial ℂ) (D i j : ℕ) : ℂ :=
  if i = 2 * D - 2 then
    (if j = D - 2 then 1 else if j = 2 * D - 2 then (D : ℂ) else 0)
  else if j < D - 1 then
    (if j ≤ i ∧ i ≤ j + D then f.coeff (i - j) else 0)
  else
    (if (j - (D - 1)) ≤ i ∧ i ≤ (j - (D - 1)) + (D - 1) then
      ((i - (j - (D - 1)) + 1 : ℕ) : ℂ) * f.coeff (i - (j - (D - 1)) + 1)
    else 0)

theorem sylvesterDeriv_eq (f : Polynomial ℂ) :
    f.sylvesterDeriv =
      Matrix.of fun (i j : Fin (f.natDegree - 1 + f.natDegree)) => sdC f f.natDegree i j := by
  by_cases hn : f.natDegree = 0
  · ext i j; exact absurd i.2 (by omega)
  · rw [Polynomial.sylvesterDeriv, dif_neg hn, sylvester_eq]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.updateRow_apply, Matrix.of_apply, Fin.mk.injEq, sylC, sdC]
    by_cases hi' : i = 2 * f.natDegree - 2
    · simp [hi']
    · simp only [hi', if_false]
      by_cases hj1 : j < f.natDegree - 1
      · simp [hj1]
      · simp only [hj1, if_false, Polynomial.coeff_derivative]
        split_ifs <;> first | rfl | (push_cast; ring) | simp

theorem det_sylvesterDeriv (f : Polynomial ℂ) (D : ℕ) (hD : f.natDegree = D) :
    f.sylvesterDeriv.det = (Matrix.of fun (i j : Fin (D - 1 + D)) => sdC f D i j).det := by
  subst hD
  rw [sylvesterDeriv_eq]

end CatalanCore.Uniform.Decay.Machine.SylvesterEntries
