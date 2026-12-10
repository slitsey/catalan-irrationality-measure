module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineResidual
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineSubstitutionSound

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open AffinePolynomial

theorem affine_linearValue_mul (as : List ℤ) (xs : List ℝ) (B : ℝ) :
    ListPolynomial.linearValue as (xs.map (fun x => B*x))=B*ListPolynomial.linearValue as xs := by
  induction as generalizing xs with
  | nil => simp [ListPolynomial.linearValue]
  | cons a as ih =>
    cases xs with
    | nil => simp [ListPolynomial.linearValue]
    | cons x xs => simp only [List.map_cons,ListPolynomial.linearValue,ih]; ring

theorem affine_substituted_row_meaning (D : ℕ) (B : ℤ) (coords : List Poly)
    (equations : List ListPolynomial.Poly) (row : List ℤ) (θ : ℝ) (hB : B≠0)
    (hvalid : ∀ p∈equations,∀ t∈p,t.2.length=coords.length ∧ t.2.sum≤D) :
    value (linearCombination row (equations.map
      (substitute D (coords.map (fun p => powers p (D+1) [1])) (integerPowers B (D+1) 1)))) θ =
      (B : ℝ)^D*ListPolynomial.linearValue row (equations.map
        (fun p => ListPolynomial.value p (coords.map (fun q => value q θ/(B : ℝ))))) := by
  rw [value_linearCombination]
  have he : (equations.map (substitute D (coords.map (fun p => powers p (D+1) [1]))
      (integerPowers B (D+1) 1))).map (fun p => value p θ) =
      (equations.map (fun p => ListPolynomial.value p (coords.map (fun q => value q θ/(B : ℝ))))).map
        (fun x => (B : ℝ)^D*x) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro p hp
    exact substitute_meaning D B coords p θ hB (fun t ht => (hvalid p hp t ht).1)
      (fun t ht => (hvalid p hp t ht).2)
  rw [he,affine_linearValue_mul]

theorem affine_residual_mass_bound (S : ℤ) (D εden : ℕ) (p : Poly) {θ : ℝ}
    (hS : 0<S) (he : 0<εden) (hθ : |θ|≤1)
    (hcheck : (mass p : ℤ)*εden*10≤9*S^(2*D+1)) :
    |value p θ/(S : ℝ)^(2*D+1)|≤9/(10*(εden : ℝ)) := by
  have hs : (0 : ℝ)<(S : ℝ) := by exact_mod_cast hS
  have hd : (0 : ℝ)<(εden : ℝ) := by exact_mod_cast he
  have hc : (mass p : ℝ)*(εden : ℝ)*10≤9*(S : ℝ)^(2*D+1) := by exact_mod_cast hcheck
  rw [abs_div,abs_of_pos (pow_pos hs _)]
  apply (div_le_iff₀ (pow_pos hs _)).mpr
  have hm := abs_value_le_mass p hθ
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ)<10*(εden : ℝ))).mpr
  nlinarith

#print axioms affine_substituted_row_meaning
#print axioms affine_residual_mass_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
