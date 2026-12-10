module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineResidualSound
public import CatalanCore.Uniform.Root.G239.Curve.FiniteList

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open AffinePolynomial
open scoped BigOperators

theorem affine_linearValue_ofFn (n : ℕ) (row : List ℤ) (f : Fin n → ℝ) (hl : row.length=n) :
    ListPolynomial.linearValue row (List.ofFn f)=∑ i,((row[i.val]! : ℤ) : ℝ)*f i := by
  have aux : ∀ (n : ℕ) (g : Fin n → ℤ) (f : Fin n → ℝ),
      ListPolynomial.linearValue (List.ofFn g) (List.ofFn f)=∑ i,(g i : ℝ)*f i := by
    intro n
    induction n with
    | zero => intro g f; simp [ListPolynomial.linearValue]
    | succ n ih =>
      intro g f
      rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
      simp only [ListPolynomial.linearValue]
      exact congrArg (fun x => (g 0 : ℝ)*f 0+x) (ih _ _)
  calc
    ListPolynomial.linearValue row (List.ofFn f)=
        ListPolynomial.linearValue (List.ofFn (fun i : Fin n => row[i.val]!)) (List.ofFn f) := by
      congr 1
      exact (IntegerSystem.ofFn_getElemBang row hl).symm
    _ = _ := aux n _ f

theorem affine_coordinates_value (S δ c l : ℤ) (θ : ℝ) (hS : S≠0) :
    value [c*S,δ*l] θ/((S*S : ℤ) : ℝ) =
      (c : ℝ)/(S : ℝ)+(l : ℝ)/(S : ℝ)*((δ : ℝ)/(S : ℝ)*θ) := by
  have hs : (S : ℝ)≠0 := by exact_mod_cast hS
  simp only [value,zero_mul,add_zero,Int.cast_mul]
  field_simp
  ring

theorem affine_normalized_coordinates (S δ : ℤ) (centre slopes : List ℤ) (θ : ℝ)
    (hS : S≠0) :
    (affineCoordinatePolynomials S δ centre slopes).map (fun p => value p θ/((S*S : ℤ) : ℝ)) =
      (centre.zip (S::slopes)).map (fun (c,l) =>
        (c : ℝ)/(S : ℝ)+(l : ℝ)/(S : ℝ)*((δ : ℝ)/(S : ℝ)*θ)) := by
  simp only [affineCoordinatePolynomials,List.map_map]
  apply List.map_congr_left
  intro p _
  exact affine_coordinates_value S δ p.1 p.2 θ hS

#print axioms affine_linearValue_ofFn
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
