module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OffRealFactors
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamAlgebra
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem outer_entry_ne_zero {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) (a : Fin 4) :
    outer C j z a a ≠ 0 := by
  fin_cases a <;> simp [outer,freePhase,Complex.exp_ne_zero]

theorem outer_single_conjugation {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ)
    (a b : Fin 4) (v : ℂ) :
    outer C j z*single a b v*(outer C j z)⁻¹ =
      single a b (outer C j z a a*v*(outer C j z b b)⁻¹) := by
  let d : Fin 4 → ℂ := fun a => outer C j z a a
  have hd : diagonal d = outer C j z := by simp only [d,outer,Matrix.diagonal_apply_eq]
  have hh := Seams.sandwich_single d d (outer_entry_ne_zero C j z) a b v
  rw [hd] at hh
  exact hh

theorem outer_elementary_conjugation {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ)
    (a b : Fin 4) (v : ℂ) :
    outer C j z*(1+single a b v)*(outer C j z)⁻¹ =
      1+single a b (outer C j z a a*v*(outer C j z b b)⁻¹) := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z)),outer_single_conjugation]

theorem remove_firstLens (O : Mat) (c v : ℂ) (a b : Fin 4) :
    O*(1+single 1 0 c)⁻¹*((1+single 1 0 c)*(1+single a b v))*O⁻¹ =
      O*(1+single a b v)*O⁻¹ := by
  have hunit := unit_elementary 1 0 (by norm_num) c
  have hi := Matrix.nonsing_inv_mul (1+single 1 0 c : Mat) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  calc
    _ = O*(((1+single 1 0 c)⁻¹*(1+single 1 0 c))*(1+single a b v))*O⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi,Matrix.one_mul]

theorem firstLens_quotient (c d : ℂ) :
    (1+single (1 : Fin 4) (0 : Fin 4) c)⁻¹*(1+single (1 : Fin 4) (0 : Fin 4) d) =
      (1 : Mat)+single 1 0 (d-c) := by
  rw [Seams.elementary_inverse 1 0 (by norm_num)]
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [Matrix.mul_apply,Matrix.single_apply,Matrix.one_apply,Fin.sum_univ_succ] <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
