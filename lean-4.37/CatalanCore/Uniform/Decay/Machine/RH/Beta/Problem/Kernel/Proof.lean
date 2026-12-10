module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.BranchSum

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open Matrix Filter Topology Set Bornology MeasureTheory

theorem kernel_inverse_row_relation {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y)
    {ξ η : ℂ} (hξ : ξ.im ≠ 0) (hη : η.im ≠ 0) :
    (Y ξ)⁻¹.row 3 ᵥ* Y η = (2 * Real.pi * Complex.I : ℂ) •
      dualRow t k (coefficients p t k ξ) ξ 0 η := by
  have hv := kernel_dual_row hp hD ξ
  have hbase : dualRow t k (coefficients p t k ξ) ξ 0 ξ =
      Pi.single 3 ((2 * Real.pi * Complex.I : ℂ)⁻¹) := by
    rw [dualRow_at_base, coefficient_pairing hp hD ξ (show 0 < p.n from hp.1)]
    funext i
    fin_cases i <;> simp
  have ha := inverse_row_of_row_value hp hD hY hv hξ hbase
  have hr := row_eq_combination hp hD hY hv hη
  have hh := congrArg (fun w : Fin 4 → ℂ => (2 * Real.pi * Complex.I : ℂ) • w) hr
  rw [ha, Matrix.smul_vecMul, smul_smul] at hh
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  rw [mul_inv_cancel₀ hd, one_smul] at hh
  exact hh.symm

theorem kernel_inverse_sum {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y)
    {ξ η : ℂ} (hξ : ξ.im ≠ 0) (hη : η.im ≠ 0) :
    (∑ i : Fin 4, (Y ξ)⁻¹ 3 i *
      (z₂ η^(-p.g) * Y η i 0 + z₁ η^(-p.g) * Y η i 1)) =
      (4 * Real.pi * Complex.I) * (η-ξ) * kernel p t k ξ η := by
  have hr := kernel_inverse_row_relation hp hD hY hξ hη
  have h0 : ((Y ξ)⁻¹.row 3 ᵥ* Y η) 0 = (2 * Real.pi * Complex.I) *
      dualRow t k (coefficients p t k ξ) ξ 0 η 0 := by
    simpa only [Pi.smul_apply,smul_eq_mul] using congrFun hr 0
  have h1 : ((Y ξ)⁻¹.row 3 ᵥ* Y η) 1 = (2 * Real.pi * Complex.I) *
      dualRow t k (coefficients p t k ξ) ξ 0 η 1 := by
    simpa only [Pi.smul_apply,smul_eq_mul] using congrFun hr 1
  have hs : (∑ i : Fin 4, (Y ξ)⁻¹ 3 i *
      (z₂ η^(-p.g) * Y η i 0 + z₁ η^(-p.g) * Y η i 1)) =
      z₂ η^(-p.g) * ((Y ξ)⁻¹.row 3 ᵥ* Y η) 0 +
        z₁ η^(-p.g) * ((Y ξ)⁻¹.row 3 ᵥ* Y η) 1 := by
    simp only [Matrix.vecMul,dotProduct]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (Y ξ)⁻¹ 3 i * (z₂ η^(-p.g) * Y η i 0 + z₁ η^(-p.g) * Y η i 1) =
      z₂ η^(-p.g) * ((Y ξ)⁻¹ 3 i * Y η i 0) + z₁ η^(-p.g) * ((Y ξ)⁻¹ 3 i * Y η i 1)
    ring
  rw [hs,h0,h1,(dualRow_first t k (coefficients p t k ξ) ξ 0 η).1,
    (dualRow_first t k (coefficients p t k ξ) ξ 0 η).2]
  calc
    _ = (2 * Real.pi * Complex.I) * (η-ξ) *
        (z₂ η^(-p.g) * (branchPolynomial (coefficients p t k ξ)).eval (z₂ η) +
          z₁ η^(-p.g) * (branchPolynomial (coefficients p t k ξ)).eval (z₁ η)) := by ring
    _ = _ := by rw [kernel_branch_expression]; ring

theorem kernel_eq_proof {p : Tuple} (hp : p.Adm) {t k : ℂ} (hD : D p t k ≠ 0)
    {Y : ℂ → Matrix (Fin 4) (Fin 4) ℂ} (hY : IsSol p t k Y)
    {ξ η : ℂ} (hξ : ξ.im ≠ 0) (hη : η.im ≠ 0) :
    (η-ξ) * kernel p t k ξ η = (4 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∑ i : Fin 4, (Y ξ)⁻¹ 3 i * (z₂ η^(-p.g) * Y η i 0 + z₁ η^(-p.g) * Y η i 1) := by
  rw [kernel_inverse_sum hp hD hY hξ hη]
  have hd : (4 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  field_simp
  <;> ring

#print axioms kernel_eq_proof
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel


