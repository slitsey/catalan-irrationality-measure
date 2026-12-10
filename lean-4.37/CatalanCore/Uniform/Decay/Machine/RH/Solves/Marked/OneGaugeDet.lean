module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneGaugeExtension

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem phase_sum {P : Parameters} (C : Curve P) (z : ℂ) : ∑ a : Fin 4, phase C a z = 0 := by
  unfold phase
  split_ifs with him
  · exact C.g_sum z him
  · rw [← star_sum, C.g_sum (star z) (by simpa using neg_nonneg.mpr (le_of_not_ge him)), star_zero]

theorem outer_determinant {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) :
    (outer C j z).det = freePhase C j := by
  have hs := phase_sum C z
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs
  change phase C 0 z + (phase C 1 z + (phase C 2 z + phase C 3 z)) = 0 at hs
  have he : Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 0 z) *
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 1 z) *
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 2 z) *
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 3 z) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hsum : (((P.n0 * j : ℝ) : ℂ) * phase C 0 z + ((P.n0 * j : ℝ) : ℂ) * phase C 1 z +
        ((P.n0 * j : ℝ) : ℂ) * phase C 2 z + ((P.n0 * j : ℝ) : ℂ) * phase C 3 z) = 0 := by
      linear_combination (((P.n0 * j : ℝ) : ℂ)) * hs
    rw [hsum, Complex.exp_zero]
  unfold outer
  rw [Matrix.det_diagonal]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ]
  change Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 0 z) *
    (Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 1 z) * freePhase C j *
      (Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 2 z) *
        Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 3 z))) = freePhase C j
  calc
    _ = (Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 0 z) *
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 1 z) *
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 2 z) *
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C 3 z)) * freePhase C j := by ring
    _ = _ := by rw [he, one_mul]

theorem oneModel_determinant {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ) :
    (oneModel κ z).det = (oneBase (Beta.sq z)).det := by
  unfold oneModel oneUpper oneLower
  split_ifs <;> rw [Matrix.det_mul, Matrix.det_diagonal] <;>
    simp [Fin.prod_univ_succ, hκ] <;> field_simp [hκ] <;> ring

theorem oneRawGauge_determinant {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    (oneRawGauge C j z).det = freePhase C j := by
  have hk : gapPhase C j ≠ 0 := by simp [gapPhase, Complex.exp_ne_zero]
  have hb := Matrix.det_nonsing_inv_mul_det (A := oneBase (Beta.sq z))
    ((Matrix.isUnit_iff_isUnit_det _).mp (oneBase_unit (Beta.sq_ne_zero_offReal hz)))
  unfold oneRawGauge onePrincipal
  rw [Matrix.det_mul, Matrix.det_mul, oneModel_determinant hk, outer_determinant]
  calc
    _ = freePhase C j * (((oneBase (Beta.sq z))⁻¹).det * (oneBase (Beta.sq z)).det) := by ring
    _ = _ := by rw [hb, mul_one]

theorem analytic_matrix_unit_of_det_off_real {U : Set ℂ} (hU : IsOpen U) {H : ℂ → Mat}
    (hH : DifferentiableOn ℂ H U) {c : ℂ} (hc : c ≠ 0)
    (hdet : ∀ z ∈ U, z.im ≠ 0 → (H z).det = c) : ∀ z ∈ U, IsUnit (H z) := by
  have hd : ContinuousOn (fun z => (H z).det - c) U :=
    ((continuous_id.matrix_det).comp_continuousOn hH.continuousOn).sub continuousOn_const
  intro z hz
  have hb : ‖(H z).det - c‖ ≤ 0 := by
    apply norm_bound_of_nonreal hU hd (hz := hz)
    intro w hw him
    simp only [hdet w hw him, sub_self, norm_zero, le_refl]
  have he : (H z).det = c := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  rw [Matrix.isUnit_iff_isUnit_det, he]
  exact isUnit_iff_ne_zero.mpr hc

theorem one_principal_unit_gauge {P : Parameters} (C : Curve P) (j : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hL : ρ < 1 - C.s₂) (hR : ρ < C.m₁ - 1) :
    ∃ H : ℂ → Mat, DifferentiableOn ℂ H (Metric.ball (1 : ℂ) ρ) ∧
      (∀ z ∈ Metric.ball (1 : ℂ) ρ, IsUnit (H z)) ∧
      ∀ z ∈ Metric.ball (1 : ℂ) ρ, z.im ≠ 0 → H z = oneRawGauge C j z := by
  obtain ⟨H, hH, he⟩ := one_principal_gauge_extension C j hρ hL hR
  refine ⟨H, hH, ?_, he⟩
  apply analytic_matrix_unit_of_det_off_real Metric.isOpen_ball hH (Complex.exp_ne_zero _)
  intro z hz him
  rw [he z hz him]
  exact oneRawGauge_determinant C j him

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
