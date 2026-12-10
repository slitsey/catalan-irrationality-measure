module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial

open Finset

noncomputable def termDifferential {n : ℕ} (t : Term n) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  (t.coeff : ℝ) • ∑ j, (∏ k ∈ Finset.univ.erase j, x k ^ t.powers k) •
    ((t.powers j • x j ^ (t.powers j - 1)) • ContinuousLinearMap.proj j)

noncomputable def differential {n : ℕ} (p : Poly n) (x : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  (p.map (fun t => termDifferential t x)).sum

theorem term_hasFDerivAt {n : ℕ} (t : Term n) (x : Fin n → ℝ) :
    HasFDerivAt (termValue t) (termDifferential t x) x := by
  have hp := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
    (g := fun j (z : Fin n → ℝ) => z j ^ t.powers j)
    (g' := fun j => (t.powers j • x j ^ (t.powers j - 1)) • ContinuousLinearMap.proj j)
    (fun j _ => (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.pow (t.powers j))
  change HasFDerivAt (fun z : Fin n → ℝ => (t.coeff : ℝ) * ∏ i, z i ^ t.powers i)
    ((t.coeff : ℝ) • ∑ j, (∏ k ∈ Finset.univ.erase j, x k ^ t.powers k) •
      ((t.powers j • x j ^ (t.powers j - 1)) • ContinuousLinearMap.proj j)) x
  exact hp.const_mul (t.coeff : ℝ)

theorem hasFDerivAt {n : ℕ} (p : Poly n) (x : Fin n → ℝ) :
    HasFDerivAt (value p) (differential p x) x := by
  induction p with
  | nil =>
    change HasFDerivAt (fun _ : Fin n → ℝ => (0 : ℝ)) 0 x
    exact hasFDerivAt_const (0 : ℝ) x
  | cons t p ih =>
    change HasFDerivAt (fun z => termValue t z + value p z)
      (termDifferential t x + differential p x) x
    exact (term_hasFDerivAt t x).add ih

theorem continuous {n : ℕ} (p : Poly n) : Continuous (value p) := by
  exact continuous_iff_continuousAt.mpr (fun x => (hasFDerivAt p x).continuousAt)

theorem termDifferential_column {n : ℕ} (t : Term n) (x : Fin n → ℝ) (j : Fin n) :
    termDifferential t x (Pi.single j 1) =
      (t.coeff : ℝ) * ((t.powers j : ℝ) * x j ^ (t.powers j - 1)) *
        ∏ k ∈ Finset.univ.erase j, x k ^ t.powers k := by
  classical
  simp [termDifferential,
    Pi.single_apply, mul_comm, mul_left_comm, mul_assoc]

theorem updated_powers {n : ℕ} (t : Term n) (x : Fin n → ℝ) (j : Fin n) :
    (∏ k, x k ^ Function.update t.powers j (t.powers j - 1) k) =
      x j ^ (t.powers j - 1) * ∏ k ∈ Finset.univ.erase j, x k ^ t.powers k := by
  classical
  rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin n))
    (fun k => x k ^ Function.update t.powers j (t.powers j - 1) k) (Finset.mem_univ j)]
  rw [Function.update_self, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

theorem derivative_value {n : ℕ} (p : Poly n) (j : Fin n) (x : Fin n → ℝ) :
    value (derivative p j) x = differential p x (Pi.single j 1) := by
  classical
  induction p with
  | nil => simp [derivative, value, differential]
  | cons t p ih =>
    by_cases he : t.powers j = 0
    · simp only [derivative, value, differential] at ih
      simpa [derivative, he, value, differential, termDifferential_column] using ih
    · simp only [derivative, List.filterMap_cons, he, ↓reduceIte,
        value, List.map_cons, List.sum_cons, differential,
        ContinuousLinearMap.add_apply] at *
      rw [ih, termDifferential_column]
      congr 1
      simp only [termValue, Int.cast_mul, Int.cast_natCast, updated_powers]
      ring

#print axioms term_hasFDerivAt
#print axioms hasFDerivAt
#print axioms derivative_value

end CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial
