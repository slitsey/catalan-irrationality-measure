module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelQuotient

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

theorem unit_elementary (a b : Fin 4) (hab : a ≠ b) (c : ℂ) :
    IsUnit (1 + Matrix.single a b c : Mat) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨2, ?_⟩
  rw [pow_two]
  exact Matrix.single_mul_single_of_ne c a b a hab.symm c

theorem lensMatrix_unit (P : Parameters) (D : Lenses) (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (lensMatrix P D j t k o z) := by
  unfold lensMatrix
  exact ((unit_elementary 1 0 (by decide) _).mul (unit_elementary 2 0 (by decide) _)).mul
    (unit_elementary 3 2 (by decide) _)

theorem outer_unit {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) : IsUnit (outer C j z) := by
  unfold outer
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [freePhase, Complex.exp_ne_zero]

theorem outerConstant_unit {P : Parameters} (C : Curve P) (j : ℕ) : IsUnit (outerConstant C j) := by
  unfold outerConstant
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro a
  fin_cases a <;> simp [freePhase, Complex.exp_ne_zero]

theorem gapPhase_norm {P : Parameters} (C : Curve P) (j : ℕ) : ‖gapPhase C j‖ = 1 := by
  simp [gapPhase, Complex.norm_exp]

theorem freePhase_norm {P : Parameters} (C : Curve P) (j : ℕ) : ‖freePhase C j‖ = 1 := by
  have hcb : (C.g 0 C.cb).re - (C.g 1 C.cb).re = 0 := by simpa only [Complex.sub_re] using C.g_cb
  simp [freePhase, Complex.norm_exp, Complex.mul_re, hcb]

/-- Both common right factors cancel in ratios of normalized exact frames. -/
theorem normalized_ratio {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U V : Set ℂ}
    (A : Local P C δ D U) (B : Local P C δ D V) {j : ℕ} (hjB : B.start ≤ j)
    {t k : ℂ} (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ Real.exp (-δ * j)) (o : Offset P)
    {z : ℂ} (hzV : z ∈ V) (him : z.im ≠ 0) :
    A.F j t k o z * (B.F j t k o z)⁻¹ =
      normalizedFrame P C D A.F j t k o z * (normalizedFrame P C D B.F j t k o z)⁻¹ := by
  have hB := B.unit j hjB t ht k hk o z hzV him
  have hD := outer_unit C j z
  have hDi : IsUnit ((outer C j z)⁻¹) := (Matrix.isUnit_nonsing_inv_iff).mpr hD
  have hBJ : IsUnit (B.F j t k o z * (lensMatrix P D j t k o z * (outer C j z)⁻¹)) :=
    hB.mul ((lensMatrix_unit P D j t k o z).mul hDi)
  simpa only [normalizedFrame, Matrix.mul_assoc] using
    (ratio_cancel (A := A.F j t k o z) hB hBJ).symm

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

