module

public import CatalanCore.Uniform.Decay.Machine.RH.HardEdge

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Matrix Set
open scoped Matrix.Norms.Operator

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

theorem edge_differentiableOn : DifferentiableOn ℂ edge {s : ℂ | s ≠ 0} := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [edge]
  all_goals
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := exact hs)

theorem edge_unit {s : ℂ} (hs : s ≠ 0) : IsUnit (edge s) := by
  rw [Matrix.isUnit_iff_isUnit_det, (hardEdge hs).2.1]
  exact (isUnit_iff_ne_zero).mpr (by norm_num)

noncomputable def upperBlock (E D : ℂ → Mat2) (s : ℂ → ℂ) (z : ℂ) : Mat2 :=
  E z * edge (s z) * D z

noncomputable def lowerBlock (E D : ℂ → Mat2) (s : ℂ → ℂ) (z : ℂ) : Mat2 :=
  E z * edge (-s z) * D z

theorem block_differentiableOn {U : Set ℂ} {E D : ℂ → Mat2} {s : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E U) (hD : DifferentiableOn ℂ D U)
    (hs : DifferentiableOn ℂ s U) (hs0 : ∀ z ∈ U, s z ≠ 0) :
    DifferentiableOn ℂ (upperBlock E D s) U ∧
    DifferentiableOn ℂ (lowerBlock E D s) U := by
  constructor
  · exact (hE.mul (edge_differentiableOn.comp hs hs0)).mul hD
  · exact (hE.mul (edge_differentiableOn.comp hs.neg (fun z hz => neg_ne_zero.mpr (hs0 z hz)))).mul hD

theorem block_unit {E D : ℂ → Mat2} {s : ℂ → ℂ} {z : ℂ}
    (hE : IsUnit (E z)) (hD : IsUnit (D z)) (hs : s z ≠ 0) :
    IsUnit (upperBlock E D s z) ∧ IsUnit (lowerBlock E D s z) :=
  ⟨(hE.mul (edge_unit hs)).mul hD, (hE.mul (edge_unit (neg_ne_zero.mpr hs))).mul hD⟩

theorem block_jump {E D : ℂ → Mat2} {s : ℂ → ℂ} {z : ℂ}
    (hD : IsUnit (D z)) (hs : s z ≠ 0) :
    upperBlock E D s z = lowerBlock E D s z *
      ((D z)⁻¹ * !![1, 2 / s z; 0, 1] * D z) := by
  have hd := Matrix.mul_nonsing_inv (D z) ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  simp only [upperBlock, lowerBlock, (hardEdge hs).1, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D z) (D z)⁻¹, hd]
  simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

