module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.DualRow

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open Matrix Filter Topology Set Bornology MeasureTheory

theorem kernel_branch_expression (p : Tuple) (t k ξ η : ℂ) :
    z₂ η^(-p.g) * (branchPolynomial (coefficients p t k ξ)).eval (z₂ η) +
      z₁ η^(-p.g) * (branchPolynomial (coefficients p t k ξ)).eval (z₁ η) =
      2 * kernel p t k ξ η := by
  rw [kernel_eq_sum_coefficients, eval_branchPolynomial, eval_branchPolynomial,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have h2 : z₂ η^(-p.g) * z₂ η^r.val = z₂ η^((r : ℤ)-p.g) := by
    rw [← zpow_natCast, ← zpow_add₀ (z₂_ne_zero η)]
    congr 1
    ring
  have h1 : z₁ η^(-p.g) * z₁ η^r.val = z₁ η^((r : ℤ)-p.g) := by
    rw [← zpow_natCast, ← zpow_add₀ (z₁_ne_zero η)]
    congr 1
    ring
  rw [chebyshev_eval_branches]
  linear_combination coefficients p t k ξ r * h2 + coefficients p t k ξ r * h1

theorem coefficient_pairing {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    (ξ : ℂ) {c : ℕ} (hc : c < p.n) : polynomialPairing t k (coefficients p t k ξ) c = ξ^c := by
  have hh := congrFun (coefficients_pairing hD ξ) ⟨c,hc⟩
  exact hh

theorem kernel_dual_row {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0) (ξ : ℂ) :
    IsRow p t k (dualNormalization t k (coefficients p t k ξ) ξ 0)
      (dualRow t k (coefficients p t k ξ) ξ 0) := by
  apply isRow_dualRow hp
  intro c hc
  rw [dualDensity_moment hp, coefficient_pairing hp hD ξ (by omega),
    coefficient_pairing hp hD ξ (by omega), zero_mul, add_zero, pow_succ]
  ring

#print axioms kernel_dual_row
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
