module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Contraction
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Matrix

noncomputable def rowFunction (p : Tuple) (x : Fin p.n → ℂ) (η : ℂ) : ℂ :=
  ∑ r : Fin p.n, x r * (Polynomial.Chebyshev.T ℂ ((r : ℤ) - p.g)).eval η

theorem continuous_rowFunction (p : Tuple) (x : Fin p.n → ℂ) :
    Continuous (rowFunction p x) := by
  unfold rowFunction
  fun_prop

theorem rowFunction_eq_average (p : Tuple) (x : Fin p.n → ℂ) (η : ℂ) :
    rowFunction p x η =
      ((∑ r : Fin p.n, x r * z₁ η ^ ((r : ℤ) - p.g)) +
        ∑ r : Fin p.n, x r * z₂ η ^ ((r : ℤ) - p.g)) / 2 := by
  simp only [rowFunction, chebyshev_eval_branches, ← mul_div_assoc, mul_add,
    Finset.sum_div, Finset.sum_add_distrib, add_div]

/-- Vanishing of the symmetric evaluation implies vanishing of the displacement
moments, without any assertion of independence of the Chebyshev rows. -/
theorem row_displacement_eq_zero_of_integral
    {P : CatalanMeasure.Parametric.Parameters} {j : ℕ}
    (μ : Measure ℂ) (w : ℂ → ℂ)
    (hL : ∀ (r c : Fin (nominal P j).n), L P j r c =
      ∫ z, (Polynomial.Chebyshev.T ℂ ((r : ℤ) - (nominal P j).g)).eval z *
        z ^ (c : ℕ) * w z ∂μ)
    (hi : ∀ (r c : Fin (nominal P j).n), Integrable (fun z =>
      (Polynomial.Chebyshev.T ℂ ((r : ℤ) - (nominal P j).g)).eval z *
        z ^ (c : ℕ) * w z) μ)
    (x : Fin (nominal P j).n → ℂ)
    (hx : ∀ᵐ z ∂μ, rowFunction (nominal P j) x z = 0) : x ᵥ* L P j = 0 := by
  classical
  ext c
  change (∑ r, x r * L P j r c) = 0
  simp_rw [hL, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun r _ => (hi r c).const_mul (x r))]
  apply integral_eq_zero_of_ae
  filter_upwards [hx] with z hz
  calc
    (∑ r, x r * ((Polynomial.Chebyshev.T ℂ ((r : ℤ) - (nominal P j).g)).eval z *
      z ^ (c : ℕ) * w z)) = rowFunction (nominal P j) x z * z ^ (c : ℕ) * w z := by
        simp only [rowFunction, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        ring
    _ = 0 := by rw [hz, zero_mul, zero_mul]

#print axioms rowFunction_eq_average
#print axioms row_displacement_eq_zero_of_integral

end CatalanCore.Uniform.Decay.Machine.RH.Beta
