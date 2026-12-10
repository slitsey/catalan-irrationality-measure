module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.InnerDefs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
theorem nodeParameter_half_delta : ((nodeListDelta/2 : ℤ) : ℝ)=(nodeListDelta : ℝ)/2 := by
  have h : 2*(nodeListDelta/2 : ℤ)=nodeListDelta := by norm_num [nodeListDelta]
  have hr : (2 : ℝ)*((nodeListDelta/2 : ℤ) : ℝ)=(nodeListDelta : ℝ) := by exact_mod_cast h
  linarith

theorem nodeParameterInnerLeft_val : nodeParameterInnerLeft.val=
    ((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (-1 : ℝ)*((nodeListDelta/2 : ℤ) : ℝ)/(nodeListScale : ℝ) := by
  simp only [nodeParameterInnerLeft,nodeParameterLo,nodeParameterHi,Rat.cast_div,
    Rat.cast_sub,Rat.cast_add,Rat.cast_intCast,Int.cast_sub,Int.cast_add]
  rw [nodeParameter_half_delta]
  ring

theorem nodeParameterInnerRight_val : nodeParameterInnerRight.val=
    ((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (1 : ℝ)*((nodeListDelta/2 : ℤ) : ℝ)/(nodeListScale : ℝ) := by
  simp only [nodeParameterInnerRight,nodeParameterLo,nodeParameterHi,Rat.cast_div,
    Rat.cast_sub,Rat.cast_add,Rat.cast_intCast,Int.cast_sub,Int.cast_add]
  rw [nodeParameter_half_delta]
  ring
end CatalanCore.Uniform.Root.G239.Curve
