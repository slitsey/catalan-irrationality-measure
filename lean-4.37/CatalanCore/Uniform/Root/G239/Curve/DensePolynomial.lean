module

public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

theorem densePolynomial_value (coefficients : List ℤ) (basis : List (List ℕ))
    (x : List ℝ) : value (densePolynomial coefficients basis) x =
      linearValue coefficients (basis.map (fun es => monomial es x)) := by
  induction coefficients generalizing basis with
  | nil => simp [densePolynomial, value, linearValue]
  | cons a coefficients ih =>
    cases basis with
    | nil => simp [densePolynomial, value, linearValue]
    | cons es basis =>
      by_cases ha : a=0
      · simp only [densePolynomial, ha, ↓reduceIte, List.map_cons,
          linearValue, Int.cast_zero, zero_mul, zero_add]
        exact ih basis
      · simp only [densePolynomial, ha, ↓reduceIte, value, List.map_cons,
          List.sum_cons, linearValue]
        rw [← ih basis]
        rfl

theorem densePolynomial_all (coefficients : List ℤ) (basis : List (List ℕ)) (Q : List ℕ → Prop)
    (hb : ∀ es ∈ basis, Q es) : ∀ t ∈ densePolynomial coefficients basis, Q t.2 := by
  induction coefficients generalizing basis with
  | nil => simp [densePolynomial]
  | cons a coefficients ih =>
    cases basis with
    | nil => simp [densePolynomial]
    | cons es basis =>
      have ht : ∀ es ∈ basis, Q es := fun es he => hb es (by simp [he])
      by_cases ha : a=0
      · simpa only [densePolynomial, ha, ↓reduceIte] using ih basis ht
      · simp only [densePolynomial, ha, ↓reduceIte, List.mem_cons]
        intro t h
        rcases h with rfl | h
        · exact hb es (by simp)
        · exact ih basis ht t h

theorem densePolynomial_lengths (coefficients : List ℤ) (basis : List (List ℕ)) (n : ℕ)
    (hb : ∀ es ∈ basis, es.length=n) :
    ∀ t ∈ densePolynomial coefficients basis, t.2.length=n :=
  densePolynomial_all coefficients basis (fun es => es.length=n) hb

#print axioms densePolynomial_value
#print axioms densePolynomial_lengths

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
