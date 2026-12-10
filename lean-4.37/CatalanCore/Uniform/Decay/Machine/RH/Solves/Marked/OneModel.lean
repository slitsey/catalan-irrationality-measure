module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneCharacters
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.FirstColumns
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem oneBase_analytic {q : ℂ → ℂ} {z : ℂ} (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (fun w => oneBase (q w)) z := by
  apply analyticAt_matrix_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [oneBase, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;>
      first | exact hq | exact hq.neg | exact analyticAt_const

theorem oneUpper_analytic (κ : ℂ) {q : ℂ → ℂ} {z : ℂ} (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (fun w => oneUpper κ (q w)) z := by
  exact (oneBase_analytic hq).mul analyticAt_const

theorem oneLower_analytic (κ : ℂ) {q : ℂ → ℂ} {z : ℂ} (hq : AnalyticAt ℂ q z) :
    AnalyticAt ℂ (fun w => oneLower κ (q w)) z := by
  exact (oneBase_analytic hq).mul analyticAt_const

noncomputable def oneModel (κ z : ℂ) : Mat :=
  if 0 ≤ z.im then oneUpper κ (Beta.sq z) else oneLower κ (Beta.sq z)

theorem oneModel_unit {κ : ℂ} (hκ : κ ≠ 0) {z : ℂ} (him : z.im ≠ 0) :
    IsUnit (oneModel κ z) := by
  unfold oneModel
  split_ifs
  · exact oneUpper_unit hκ (Beta.sq_ne_zero_offReal him)
  · exact oneLower_unit hκ (Beta.sq_ne_zero_offReal him)

theorem oneModel_holo (κ : ℂ) :
    DifferentiableOn ℂ (oneModel κ) {z | z.im ≠ 0} := by
  intro z hz
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  have hq := Beta.differentiableOn_sq.analyticAt (hopen.mem_nhds hz)
  by_cases him : 0 ≤ z.im
  · have hp : 0 < z.im := lt_of_le_of_ne him (Ne.symm hz)
    have heq : oneModel κ =ᶠ[𝓝 z] (fun w => oneUpper κ (Beta.sq w)) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp] with w hw
      simp only [oneModel, if_pos hw.le]
    exact ((oneUpper_analytic κ hq).congr heq.symm).differentiableAt.differentiableWithinAt
  · have hp : z.im < 0 := lt_of_not_ge him
    have heq : oneModel κ =ᶠ[𝓝 z] (fun w => oneLower κ (Beta.sq w)) := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hp] with w hw
      simp only [oneModel, if_neg (not_le_of_gt hw)]
    exact ((oneLower_analytic κ hq).congr heq.symm).differentiableAt.differentiableWithinAt

theorem oneModel_left_germ {κ : ℂ} (hκ : κ ≠ 0) {x : ℝ} (hx : -1 < x ∧ x < 1) :
    ∃ A : ℂ → Mat, AnalyticAt ℂ A (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → oneModel κ z = A z) ∧
      (z.im < 0 → oneModel κ z * zeroLowerInverse κ = A z) := by
  refine ⟨fun z => oneUpper κ (Beta.cutSq z), oneUpper_analytic κ (Beta.analyticAt_cutSq hx), ?_⟩
  intro z
  constructor
  · intro him
    simp only [oneModel, if_pos him.le, Beta.sq_upper z him]
  · intro him
    simp only [oneModel, if_neg (not_le_of_gt him), Beta.sq_lower z him]
    exact one_left_character hκ _

theorem oneModel_right_germ {κ : ℂ} (hκ : κ ≠ 0) {x : ℝ} (hx : 1 < x) :
    ∃ A : ℂ → Mat, AnalyticAt ℂ A (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → oneModel κ z = A z) ∧
      (z.im < 0 → oneModel κ z * diagonal (![κ⁻¹ ^ 2, 1, κ ^ 2, 1] : Fin 4 → ℂ) = A z) := by
  refine ⟨fun z => oneUpper κ (Beta.sq z), oneUpper_analytic κ (Beta.analyticAt_sq_positive hx), ?_⟩
  intro z
  constructor
  · intro him
    simp only [oneModel, if_pos him.le]
  · intro him
    simp only [oneModel, if_neg (not_le_of_gt him)]
    exact one_right_character hκ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
