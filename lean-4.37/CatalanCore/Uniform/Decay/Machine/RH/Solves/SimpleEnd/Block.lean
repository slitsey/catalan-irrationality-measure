module

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Model
public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix Set
open AiryProof
open scoped Matrix.Norms.Operator

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

def upperBlock (E D : ℂ → Mat2) (f : ℂ → ℂ) (s : ℂ) (z : ℂ) : Mat2 :=
  E z * upper (s * f z) * D z

def lowerBlock (E D : ℂ → Mat2) (f : ℂ → ℂ) (s : ℂ) (z : ℂ) : Mat2 :=
  E z * lower (s * f z) * D z

theorem lower_unit (z : ℂ) : IsUnit (lower z) := by
  have he : lower z = upper z * !![1, -1; 0, 1] := by
    rw [jump]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [he]
  apply (upper_isUnit z).mul
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp [Matrix.det_fin_two]

theorem block_differentiableOn {U : Set ℂ} {E D : ℂ → Mat2} {f : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E U) (hD : DifferentiableOn ℂ D U)
    (hf : DifferentiableOn ℂ f U) (s : ℂ) :
    DifferentiableOn ℂ (upperBlock E D f s) U ∧
    DifferentiableOn ℂ (lowerBlock E D f s) U := by
  constructor
  · exact (hE.mul (upper_differentiable.comp_differentiableOn (hf.const_mul s))).mul hD
  · exact (hE.mul (lower_differentiable.comp_differentiableOn (hf.const_mul s))).mul hD

theorem block_unit {E D : ℂ → Mat2} {f : ℂ → ℂ} {s z : ℂ}
    (hE : IsUnit (E z)) (hD : IsUnit (D z)) :
    IsUnit (upperBlock E D f s z) ∧ IsUnit (lowerBlock E D f s z) :=
  ⟨(hE.mul (upper_isUnit _)).mul hD, (hE.mul (lower_unit _)).mul hD⟩

theorem block_jump {E D : ℂ → Mat2} {f : ℂ → ℂ} {s z : ℂ}
    (hD : IsUnit (D z)) :
    upperBlock E D f s z = lowerBlock E D f s z *
      ((D z)⁻¹ * !![1, 1; 0, 1] * D z) := by
  have hd := Matrix.mul_nonsing_inv (D z) ((Matrix.isUnit_iff_isUnit_det _).mp hD)
  simp only [upperBlock, lowerBlock, jump, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D z) (D z)⁻¹, hd]
  simp

theorem diagonal_unit {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    IsUnit (!![c, 0; 0, d] : Mat2) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp [Matrix.det_fin_two, hc, hd]

theorem diagonal_jump {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (!![c, 0; 0, d] : Mat2)⁻¹ * !![1, 1; 0, 1] * !![c, 0; 0, d] =
      !![1, d / c; 0, 1] := by
  have hi : (!![c, 0; 0, d] : Mat2)⁻¹ = !![c⁻¹, 0; 0, d⁻¹] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hd]
  rw [hi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hd, div_eq_mul_inv, mul_comm]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
