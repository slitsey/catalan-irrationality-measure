module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.PolynomialNode
public import CatalanCore.Uniform.Root.G239.Curve.LocalPolynomials

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked

open Filter Topology Set Complex Polynomial AlgebraicData

theorem translated_second_y (c : Fin 5 → ℂ[X]) (y z : ℂ) :
    (quarticFamily c z).derivative.derivative.eval y=2*(translatedCoefficients c y 2).eval z := by
  simp only [quarticFamily,translatedCoefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Polynomial.derivative_add,Polynomial.derivative_C_mul,Polynomial.derivative_X_pow,
    Polynomial.derivative_C,Polynomial.derivative_X,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_zero]
  norm_num
  ring

theorem translated_parameter_y (c : Fin 5 → ℂ[X]) (y z : ℂ) :
    deriv (fun t => (quarticFamily c t).derivative.eval y) z=
      (translatedCoefficients c y 1).derivative.eval z := by
  have he : (fun t => (quarticFamily c t).derivative.eval y)=
      fun t => (translatedCoefficients c y 1).eval t := by
    funext t
    simp [quarticFamily_derivative,translatedCoefficients,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C]
  rw [he,Polynomial.deriv]

theorem translated_parameter_second (c : Fin 5 → ℂ[X]) (y z : ℂ) :
    deriv (fun t => deriv (fun u => (quarticFamily c u).eval y) t) z=
      (translatedCoefficients c y 0).derivative.derivative.eval z := by
  have he : (fun u => (quarticFamily c u).eval y)=
      fun u => (translatedCoefficients c y 0).eval u := by
    funext u
    exact (familySlice_eval c y u).symm
  rw [he]
  simp only [Polynomial.deriv]

theorem polynomial_node_branches_of_ordinary (c : Fin 5 → ℂ[X]) {z y : ℂ}
    (h : OrdinaryLocalNode (quarticFamily c) y z) :
    ∃ f g : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧ f 0=y ∧ g 0=y ∧
      deriv f 0 ≠ deriv g 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ),
        (quarticFamily c (z+t)).eval (f t)=0 ∧ (quarticFamily c (z+t)).eval (g t)=0 := by
  apply polynomial_node_branches c h.1 h.2.1 h.2.2.1
  · simpa only [translated_second_y] using h.2.2.2.1
  · simpa only [translated_second_y,translated_parameter_y,translated_parameter_second] using h.2.2.2.2

#print axioms polynomial_node_branches_of_ordinary

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
