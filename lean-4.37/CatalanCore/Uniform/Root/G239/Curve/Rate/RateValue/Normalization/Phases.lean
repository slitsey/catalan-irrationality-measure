module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Elementary
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.RowSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.ColumnSigns
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensReal
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex
open CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem referencePotential_real_zero (C : Curve CatalanCore.GNV.g239) (x : ℝ) :
    referencePotential C 0 (x:ℂ)=(C.g 0 x).re+
      (89/232:ℝ)*Real.log ‖(x:ℂ)+Complex.I‖-(21/232:ℝ)*Real.log ‖Beta.z₂ x‖+
      (15/232:ℝ)*Real.log |x-1|-(315/232:ℝ)*Real.log |x| := by
  have hZ : (x:ℂ)+Beta.sqUpper x=Beta.z₂ x := by rw [Beta.sqUpper_eq_sq (by simp)]; rfl
  have h1 : (x:ℂ)-1=((x-1:ℝ):ℂ) := by push_cast; rfl
  simp only [referencePotential,Matrix.cons_val_zero,hZ,h1,Complex.norm_real,Real.norm_eq_abs]
  norm_num [AlgebraicData.a1,AlgebraicData.a3,CatalanCore.GNV.g239]
  <;> ring

theorem referencePotential_real_one (C : Curve CatalanCore.GNV.g239) (x : ℝ) :
    referencePotential C 1 (x:ℂ)=(C.g 1 x).re+
      (279/232:ℝ)*Real.log ‖(x:ℂ)+Complex.I‖+(21/232:ℝ)*Real.log ‖Beta.z₂ x‖+
      (15/232:ℝ)*Real.log |x-1|-(315/232:ℝ)*Real.log |x| := by
  have hZ : (x:ℂ)+Beta.sqUpper x=Beta.z₂ x := by rw [Beta.sqUpper_eq_sq (by simp)]; rfl
  have h1 : (x:ℂ)-1=((x-1:ℝ):ℂ) := by push_cast; rfl
  simp only [referencePotential,Matrix.cons_val_succ,Matrix.cons_val_zero,hZ,h1,Complex.norm_real,Real.norm_eq_abs]
  norm_num [AlgebraicData.beta,AlgebraicData.a3,AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
  <;> ring

theorem reference_row_value (C : Curve CatalanCore.GNV.g239) (hr : (-2:ℝ)∈C.interval 1) :
    referencePotential C 0 ((-2:ℝ):ℂ)-(C.g 2 (-2)).re=(89/464:ℝ)*Real.log 5 := by
  have hh:=C.rowPhase_eq_zero_on_bands CatalanCore.GNV.g239_admissible (-2) (Or.inl hr)
  have hlog : Real.log (3/2:ℝ)=Real.log 3-Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  norm_num [Curve.rowPhase,Complex.sub_re,CatalanCore.GNV.g239] at hh
  rw [hlog] at hh
  rw [referencePotential_real_zero,reference_log_minus_two_I]
  norm_num
  linarith

theorem reference_column_value (C : Curve CatalanCore.GNV.g239) (hc : (1/2:ℝ)∈C.interval 4) :
    referencePotential C 0 ((1/2:ℝ):ℂ)+referencePotential C 1 ((1/2:ℝ):ℂ)+
      2*(C.g 2 (1/2)).re=(279/232:ℝ)*Real.log 2+(184/232:ℝ)*Real.log 5 := by
  have hcc : (1/2:ℝ)∈Icc C.s₁ C.s₂ := ⟨hc.1.le,hc.2.le⟩
  have hh:=C.colPhase_eq_zero_on_band (1/2) hcc
  have hg:=congrArg Complex.re (C.g_sum ((1/2:ℝ):ℂ) (by simp))
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Complex.add_re,Complex.zero_re] at hg
  change (C.g 0 ((1/2:ℝ):ℂ)).re+((C.g 1 ((1/2:ℝ):ℂ)).re+
    ((C.g 2 ((1/2:ℝ):ℂ)).re+(C.g 3 ((1/2:ℝ):ℂ)).re))=0 at hg
  norm_num at hg
  norm_num [Curve.colPhase,Complex.sub_re,CatalanCore.GNV.g239] at hh
  rw [reference_log_half] at hh
  rw [referencePotential_real_zero,referencePotential_real_one,reference_log_half_I]
  norm_num
  rw [reference_log_half]
  linarith

theorem reference_lens_value (C : Curve CatalanCore.GNV.g239) (hb : C.cb≤(1/2:ℝ)) :
    referencePotential C 1 ((1/2:ℝ):ℂ)-referencePotential C 0 ((1/2:ℝ):ℂ)=
      (95/232:ℝ)*Real.log 5-(190/232:ℝ)*Real.log 2 := by
  have hh:=C.lensPhase_eq_zero_on_free (1/2) ⟨hb,by norm_num⟩
  norm_num [Curve.lensPhase,Complex.sub_re,CatalanCore.GNV.g239] at hh
  rw [referencePotential_real_zero,referencePotential_real_one,reference_log_half_I]
  norm_num
  linarith

#print axioms reference_row_value
#print axioms reference_column_value
#print axioms reference_lens_value
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


