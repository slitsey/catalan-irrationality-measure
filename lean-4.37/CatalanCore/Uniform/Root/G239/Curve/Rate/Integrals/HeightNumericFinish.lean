module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightJointFacts
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FixedBoundsSound
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem height_root_error_allowance :
    (5/4 : ℝ)*((jetTotalBound heightDerivativeJet : ℝ)/(unitScale : ℝ))*(1/10000000000) ≤
      (heightRootError : ℝ)/(unitScale : ℝ) := by
  have hs : 0<(unitScale : ℝ) := by exact_mod_cast unitScale_pos
  have hh := div_le_upperQuotient (5*jetTotalBound heightDerivativeJet) (4*10000000000) (by decide)
  have hd := div_le_div_of_nonneg_right hh hs.le
  convert hd using 1 <;> simp only [heightRootError,Nat.cast_mul,Nat.cast_ofNat] <;> ring

theorem height_numeric_finish {I : ℝ}
    (hI : I≤(heightIntegerBound : ℝ)/(unitScale : ℝ)) : (232 : ℝ)*I<265483/250 := by
  have hs : 0<(unitScale : ℝ) := by exact_mod_cast unitScale_pos
  have hb : (232 : ℝ)*(heightIntegerBound : ℝ)*250<265483*(unitScale : ℝ) := by
    exact_mod_cast height_joint_facts.2.2.2.2.2
  calc
    (232 : ℝ)*I ≤ 232*((heightIntegerBound : ℝ)/(unitScale : ℝ)) :=
      mul_le_mul_of_nonneg_left hI (by norm_num)
    _ = (232*(heightIntegerBound : ℝ))/(unitScale : ℝ) := by ring
    _ < 265483/250 := by
      apply (div_lt_iff₀ hs).2
      linarith

#print axioms height_numeric_finish
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
