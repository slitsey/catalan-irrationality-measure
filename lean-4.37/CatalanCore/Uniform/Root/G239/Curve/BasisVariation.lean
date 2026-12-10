module

public import CatalanCore.Uniform.Root.G239.Curve.ListVariation

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.ListPolynomial

theorem basisVariation {n : ℕ} (basis : List (List ℕ)) (masses : List ℤ)
    (x c : Fin n → ℝ) (R : Fin n → ℤ) (w : Fin n → ℕ) (delta : ℝ)
    (hR : ∀ i, 1≤R i) (hd : 0≤delta)
    (hx : ∀ i, ‖x i‖≤(R i : ℝ)) (hc : ∀ i, ‖c i‖≤(R i : ℝ))
    (hxc : ∀ i, ‖x i-c i‖≤(w i : ℝ)*delta)
    (h : List.Forall₂ (fun es m => es.length=n ∧
      m=(weightedDegree es (List.ofFn w) : ℤ)*integerMonomial es (List.ofFn R)) basis masses) :
    List.Forall₂ (fun (m : ℤ) (p : ℝ × ℝ) => |p.1-p.2|≤(m : ℝ)*delta)
      masses (List.zip (basis.map (fun es => monomial es (List.ofFn x)))
        (basis.map (fun es => monomial es (List.ofFn c)))) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons es m basis masses h ht ih =>
    apply List.Forall₂.cons _ ih
    rw [h.2]
    exact monomial_variation es x c R w delta h.1 hR hd hx hc hxc

theorem densePolynomial_variation {n : ℕ} (a : List ℤ) (basis : List (List ℕ))
    (masses : List ℤ) (x c : Fin n → ℝ) (R : Fin n → ℤ) (w : Fin n → ℕ) (delta : ℝ)
    (hR : ∀ i, 1≤R i) (hd : 0≤delta)
    (hx : ∀ i, ‖x i‖≤(R i : ℝ)) (hc : ∀ i, ‖c i‖≤(R i : ℝ))
    (hxc : ∀ i, ‖x i-c i‖≤(w i : ℝ)*delta)
    (h : List.Forall₂ (fun es m => es.length=n ∧
      m=(weightedDegree es (List.ofFn w) : ℤ)*integerMonomial es (List.ofFn R)) basis masses) :
    |value (densePolynomial a basis) (List.ofFn x)-
      value (densePolynomial a basis) (List.ofFn c)| ≤ (denseMass a masses : ℝ)*delta := by
  rw [densePolynomial_value,densePolynomial_value]
  exact denseVariation a masses _ _ delta (by simp)
    (basisVariation basis masses x c R w delta hR hd hx hc hxc h)

#print axioms basisVariation
#print axioms densePolynomial_variation

end CatalanCore.Uniform.Root.G239.Curve.ListPolynomial
