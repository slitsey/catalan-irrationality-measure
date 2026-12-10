module

public import CatalanCore.Uniform.Root.G239.Curve.Mass

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Finset

namespace IntegerPolynomial

structure Term (n : ℕ) where
  coeff : ℤ
  powers : Fin n → ℕ

abbrev Poly (n : ℕ) := List (Term n)

def derivative {n : ℕ} (p : Poly n) (j : Fin n) : Poly n :=
  p.filterMap (fun t => if t.powers j = 0 then none else
    some ⟨t.coeff * (t.powers j : ℤ), Function.update t.powers j (t.powers j - 1)⟩)

def decodeTerm (n : ℕ) (z : ℤ) : Term n :=
  ⟨z / (8^n : ℕ), fun j => ((z % (8^n : ℕ)).toNat / 8^j.val) % 8⟩

def degree {n : ℕ} (t : Term n) : ℕ := ∑ i, t.powers i

noncomputable def termValue {n : ℕ} (t : Term n) (x : Fin n → ℝ) : ℝ :=
  (t.coeff : ℝ) * ∏ i, x i ^ t.powers i

noncomputable def value {n : ℕ} (p : Poly n) (x : Fin n → ℝ) : ℝ :=
  (p.map (fun t => termValue t x)).sum

def termMass {n : ℕ} (t : Term n) (R w : Fin n → ℕ) : ℕ :=
  t.coeff.natAbs * ((∑ i, t.powers i * w i) * ∏ i, R i ^ t.powers i)

def mass {n : ℕ} (p : Poly n) (R w : Fin n → ℕ) : ℕ :=
  (p.map (fun t => termMass t R w)).sum

def termHomogeneous {n : ℕ} (t : Term n) (C : Fin n → ℤ) (S : ℤ) (D : ℕ) : ℤ :=
  t.coeff * (∏ i, C i ^ t.powers i) * S ^ (D - degree t)

def homogeneous {n : ℕ} (p : Poly n) (C : Fin n → ℤ) (S : ℤ) (D : ℕ) : ℤ :=
  (p.map (fun t => termHomogeneous t C S D)).sum

theorem termVariation {n : ℕ} (t : Term n) (x c : Fin n → ℝ)
    (R w : Fin n → ℕ) (δ : ℝ) (hR : ∀ i, 1 ≤ R i) (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ R i) (hc : ∀ i, ‖c i‖ ≤ R i)
    (hd : ∀ i, ‖x i - c i‖ ≤ w i * δ) :
    ‖termValue t x - termValue t c‖ ≤ (termMass t R w : ℝ) * δ := by
  have hb := monomial_sub_bound t.powers x c (fun i => (R i : ℝ))
    (fun i => (w i : ℝ)) δ (fun i => by exact_mod_cast hR i)
    (fun i => Nat.cast_nonneg _) hδ hx hc hd
  rw [termValue, termValue, ← mul_sub, norm_mul]
  have h := mul_le_mul_of_nonneg_left hb (norm_nonneg (t.coeff : ℝ))
  simpa [termMass, Nat.cast_mul, Nat.cast_sum, Nat.cast_prod, Nat.cast_pow,
    Int.norm_cast_real, mul_assoc] using h

theorem variation {n : ℕ} (p : Poly n) (x c : Fin n → ℝ)
    (R w : Fin n → ℕ) (δ : ℝ) (hR : ∀ i, 1 ≤ R i) (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ R i) (hc : ∀ i, ‖c i‖ ≤ R i)
    (hd : ∀ i, ‖x i - c i‖ ≤ w i * δ) :
    ‖value p x - value p c‖ ≤ (mass p R w : ℝ) * δ := by
  induction p with
  | nil => simp [value, mass]
  | cons t p ih =>
    simp only [value, mass, List.map_cons, List.sum_cons, Nat.cast_add] at *
    calc
      _ = ‖(termValue t x - termValue t c) +
          ((p.map (fun t => termValue t x)).sum - (p.map (fun t => termValue t c)).sum)‖ := by congr 1; ring
      _ ≤ ‖termValue t x - termValue t c‖ +
          ‖(p.map (fun t => termValue t x)).sum - (p.map (fun t => termValue t c)).sum‖ := norm_add_le _ _
      _ ≤ (termMass t R w : ℝ) * δ + ((p.map (fun t => termMass t R w)).sum : ℕ) * δ :=
        add_le_add (termVariation t x c R w δ hR hδ hx hc hd) ih
      _ = _ := by ring

theorem termHomogeneous_cast {n : ℕ} (t : Term n) (C : Fin n → ℤ)
    (S : ℤ) (D : ℕ) (hS : S ≠ 0) (hD : degree t ≤ D) :
    (termHomogeneous t C S D : ℝ) =
      (S : ℝ)^D * termValue t (fun i => (C i : ℝ) / (S : ℝ)) := by
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS
  have hp : (∏ i, (S : ℝ) ^ t.powers i) = (S : ℝ) ^ degree t := by
    exact Finset.prod_pow_eq_pow_sum _ _ _
  simp only [termHomogeneous, termValue, Int.cast_mul, Int.cast_prod, Int.cast_pow,
    div_pow, Finset.prod_div_distrib, hp]
  have hpow : (S : ℝ)^D = (S : ℝ)^degree t * (S : ℝ)^(D-degree t) := by
    rw [← pow_add, Nat.add_sub_of_le hD]
  rw [hpow]
  field_simp
  <;> ring

theorem homogeneous_cast {n : ℕ} (p : Poly n) (C : Fin n → ℤ)
    (S : ℤ) (D : ℕ) (hS : S ≠ 0) (hD : ∀ t ∈ p, degree t ≤ D) :
    (homogeneous p C S D : ℝ) =
      (S : ℝ)^D * value p (fun i => (C i : ℝ) / (S : ℝ)) := by
  induction p with
  | nil => simp [homogeneous, value]
  | cons t p ih =>
    have ih' := ih (fun u hu => hD u (by simp [hu]))
    simp only [homogeneous, value] at ih'
    simp only [homogeneous, value, List.map_cons, List.sum_cons, Int.cast_add]
    rw [termHomogeneous_cast t C S D hS (hD t (by simp)), ih']
    ring

end IntegerPolynomial

end CatalanCore.Uniform.Root.G239.Curve
