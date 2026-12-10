module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Factors
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def rowLog (P : Parameters) (z : ℂ) : ℝ :=
  -(P.g0 : ℝ)*Real.log ‖Beta.z₂ z‖ + (P.h0 : ℝ)*Real.log ‖1-1/z‖ -
    ((P.n0 : ℝ)+P.b0+P.q0+P.g0)*Real.log ‖z‖
noncomputable def columnLog (P : Parameters) (z : ℂ) : ℝ :=
  (P.b0 : ℝ)*Real.log ‖z‖ + (P.q0 : ℝ)*Real.log ‖1-z‖

theorem nominal_row_norm_one (P : Parameters) {z : ℂ} (hz : z ≠ 0) (h1 : 1-1/z ≠ 0) :
    ‖rowProduct (Beta.nominal P 1) z‖ = Real.exp (rowLog P z) := by
  rw [rowProduct,norm_mul,norm_mul,norm_zpow_exp (Beta.z₂_ne_zero z),norm_zpow_exp h1,norm_zpow_exp hz,
    ← Real.exp_add,← Real.exp_add]
  congr 1
  simp [rowLog,Beta.nominal,Parameters.g,Parameters.h,Parameters.C,Parameters.L,Parameters.n,Parameters.b,Parameters.q]
  ring

theorem nominal_row_norm (P : Parameters) (j : ℕ) {z : ℂ} (hz : z ≠ 0) (h1 : 1-1/z ≠ 0) :
    ‖rowProduct (Beta.nominal P j) z‖ = Real.exp ((j : ℝ) * rowLog P z) := by
  rw [rowProduct_nominal,norm_pow,nominal_row_norm_one P hz h1,← Real.exp_natCast_mul]

theorem nominal_column_norm_one (P : Parameters) {z : ℂ} (hz : z ≠ 0) (h1 : 1-z ≠ 0) :
    ‖columnProduct (Beta.nominal P 1) z‖ = Real.exp (columnLog P z) := by
  rw [columnProduct,norm_mul,norm_zpow_exp hz,norm_zpow_exp h1,← Real.exp_add]
  congr 1
  simp [columnLog,Beta.nominal,Parameters.b,Parameters.q]

theorem nominal_column_norm (P : Parameters) (j : ℕ) {z : ℂ} (hz : z ≠ 0) (h1 : 1-z ≠ 0) :
    ‖columnProduct (Beta.nominal P j) z‖ = Real.exp ((j : ℝ) * columnLog P z) := by
  rw [columnProduct_nominal,norm_pow,nominal_column_norm_one P hz h1,← Real.exp_natCast_mul]

/-- The nominal row product has precisely the rowPhase exponent after the outer diagonal. -/
theorem normalized_row_norm {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ‖Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 x)-C.g 2 x)) *
      rowProduct (Beta.nominal P j) x‖ = Real.exp ((P.n0*j : ℝ) * C.rowPhase x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h0
  have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
  have hA : 1-1/(x : ℂ) ≠ 0 := by
    intro hh
    exact hx1 (inv_eq_one.mp (by simpa only [one_div] using (sub_eq_zero.mp hh).symm))
  rw [norm_mul,Complex.norm_exp,nominal_row_norm P j hx0 hA,← Real.exp_add]
  congr 1
  have he : (1 : ℂ)-1/(x : ℂ) = ((1-1/x : ℝ) : ℂ) := by push_cast; rfl
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.1)
  simp only [rowLog,Curve.rowPhase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.star_def,Complex.conj_re,mul_zero,sub_zero]
  rw [he,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
  field_simp [hn]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
