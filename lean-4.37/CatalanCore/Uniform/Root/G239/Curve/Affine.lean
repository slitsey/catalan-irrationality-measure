module

public import CatalanCore.Uniform.Root.G239.Curve.PolynomialDerivative

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial

open Finset

theorem termValue_factor {n : ℕ} (t : Term n) (x : Fin n → ℝ) (j : Fin n) :
    termValue t x = (t.coeff : ℝ) * x j ^ t.powers j *
      ∏ k ∈ Finset.univ.erase j, x k ^ t.powers k := by
  classical
  unfold termValue
  rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin n))
    (fun k => x k ^ t.powers k) (Finset.mem_univ j)]
  ring

theorem termValue_update {n : ℕ} (t : Term n) (x : Fin n → ℝ) (j : Fin n) (a : ℝ) :
    termValue t (Function.update x j a) = (t.coeff : ℝ) * a ^ t.powers j *
      ∏ k ∈ Finset.univ.erase j, x k ^ t.powers k := by
  classical
  rw [termValue_factor, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

theorem termValue_affine {n : ℕ} (t : Term n) (x : Fin n → ℝ) (j : Fin n) (a : ℝ)
    (hdegree : t.powers j ≤ 1) :
    termValue t (Function.update x j a) = termValue t x +
      (a-x j)*termDifferential t x (Pi.single j 1) := by
  rw [termValue_update, termValue_factor, termDifferential_column]
  generalize hprod : (∏ k ∈ Finset.univ.erase j, x k ^ t.powers k) = P
  have he : t.powers j = 0 ∨ t.powers j = 1 := by omega
  rcases he with he | he <;>
    simp only [he, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one,
      Nat.zero_sub, Nat.sub_self, zero_mul, one_mul, mul_zero, zero_add, add_zero] <;> ring

theorem affine_coordinate {n : ℕ} (p : Poly n) (x : Fin n → ℝ) (j : Fin n) (a : ℝ)
    (hdegree : ∀ t ∈ p, t.powers j ≤ 1) :
    value p (Function.update x j a) = value p x +
      (a-x j)*value (derivative p j) x := by
  rw [derivative_value]
  induction p with
  | nil => simp [value, differential]
  | cons t p ih =>
    have ht := hdegree t (by simp)
    have hp : ∀ u ∈ p, u.powers j ≤ 1 := fun u hu => hdegree u (by simp [hu])
    change termValue t (Function.update x j a) + value p (Function.update x j a) =
      (termValue t x + value p x) + (a-x j)*
        (termDifferential t x + differential p x) (Pi.single j 1)
    rw [termValue_affine t x j a ht, ih hp, ContinuousLinearMap.add_apply]
    ring

#print axioms termValue_affine
#print axioms affine_coordinate

end CatalanCore.Uniform.Root.G239.Curve.IntegerPolynomial
