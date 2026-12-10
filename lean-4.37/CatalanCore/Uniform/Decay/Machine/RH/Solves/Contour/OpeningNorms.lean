module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GlobalBandPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawNorms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Nonzero
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
open Seams

theorem opening_nominal_row_norm {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he0 : e ≠ 0) (he1 : e ≠ 1) (hmeet : MeetAt (1/2) e (C.y 0) (C.y 2))
    (hbase : C.rowPhase e = 0) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp ((P.n0*j : ℝ)*(C.g 2 z-C.g 0 z))*(rowProduct (Beta.nominal P j) z)⁻¹‖ =
      Real.exp (-(P.n0*j : ℝ)*bandPhase C 0 2 e z) := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : z ≠ 1 := by intro hh; simp [hh] at hz
  have hA := Weights.one_sub_inv_ne_zero hz0 hz1
  rw [norm_mul,norm_inv,Complex.norm_exp,nominal_row_norm P j hz0 hA,← Real.exp_neg,← Real.exp_add,
    row_band_phase hP C e he0 he1 hmeet hbase hz]
  congr 1
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,mul_zero,sub_zero]
  field_simp [hn]
  ring

theorem opening_nominal_column_norm {P : Parameters} (hP : Admissible P) (C : Curve P) (e : ℝ)
    (he : e ∈ Ioo (0 : ℝ) 1) (hmeet : MeetAt (1/2) e (C.y 2) (C.y 3))
    (hbase : C.colPhase e = 0) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp ((P.n0*j : ℝ)*(C.g 3 z-C.g 2 z))*(columnProduct (Beta.nominal P j) z)⁻¹‖ =
      Real.exp (-(P.n0*j : ℝ)*bandPhase C 2 3 e z) := by
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hP.1
  have hz0 : z ≠ 0 := by intro hh; simp [hh] at hz
  have hz1 : 1-z ≠ 0 := by intro hh; have he := sub_eq_zero.mp hh; have hh := congrArg Complex.im he; simp at hh; linarith
  rw [norm_mul,norm_inv,Complex.norm_exp,nominal_column_norm P j hz0 hz1,← Real.exp_neg,← Real.exp_add,
    column_band_phase hP C e he hmeet hbase hz]
  congr 1
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,mul_zero,sub_zero]
  field_simp [hn]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
