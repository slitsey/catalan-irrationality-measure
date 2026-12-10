module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawJump
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Nonzero
@[expose] public section
set_option autoImplicit false
open Matrix Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem intervalSq_two_eq_sq {x : ℝ} (hx : x < 1) : intervalSq 2 (x : ℂ) = Beta.sq x := by
  have hp : (-1 : ℂ)^(1/2 : ℂ) = Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num),Complex.log_neg_one]
    convert Complex.exp_pi_div_two_mul_I using 1 <;> congr 1 <;> ring
  have he : (x : ℂ)-1 = (-1 : ℂ)*((1-x : ℝ) : ℂ) := by push_cast; ring
  simp [intervalSq]
  rw [Beta.sq,he,Complex.mul_ofReal_cpow (-1) (sub_nonneg.mpr hx.le),hp]
  push_cast
  rw [add_comm (x : ℂ) 1]
  ring

theorem intervalOffsetRow_two_eq (P : Parameters) (o : Offset P) {x : ℝ} (hx : x < 1) (a : Fin 2) :
    intervalOffsetRow P o 2 a x = offsetRow P o a x := by
  fin_cases a <;> simp [intervalOffsetRow,offsetRow,intervalSq_two_eq_sq hx,Beta.z₁,Beta.z₂]

theorem offset_row_ratio (P : Parameters) (o : Offset P) {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    offsetRow P o 1 x/offsetRow P o 0 x = Beta.z₂ x^(2*(offset P o).g) := by
  have hz : (x : ℂ) ≠ 0 := by exact_mod_cast h0
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
  have hd := Weights.offsetRow_ne_zero P o 0 hz hz1
  apply (div_eq_iff hd).mpr
  simp only [offsetRow,ite_true,show (1 : Fin 2) ≠ 0 by norm_num,ite_false]
  rw [← preimage_ratio (offset P o).g (x : ℂ)]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

