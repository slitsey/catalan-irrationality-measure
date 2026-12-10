module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem root_scalar_bounds (S r k a b c d e : ℝ)
    (hS : 0<S) (hr : 0<r) (hk : 1<k)
    (hb : k*b≤S) (ha : 2*r*k*a<(k-1)*S)
    (hder : 2*k*(2*c*r^2+3*d*r+4*e)≤(k-1)*S*r^3) :
    b/S≤1/k ∧ a/S<(1-1/k)*(1/r)/2 ∧
      2*(c/S)*(1/r)+3*(d/S)*(1/r)^2+4*(e/S)*(1/r)^3≤(1-1/k)/2 := by
  have hk0 : 0<k := by linarith
  have hSn : S≠0 := ne_of_gt hS
  have hrn : r≠0 := ne_of_gt hr
  have hkn : k≠0 := ne_of_gt hk0
  constructor
  · have hh := div_le_div_of_nonneg_right hb (by positivity : (0:ℝ)≤k*S)
    convert hh using 1 <;> field_simp <;> ring
  constructor
  · have hh := div_lt_div_of_pos_right ha (by positivity : (0:ℝ)<2*r*k*S)
    convert hh using 1 <;> field_simp <;> ring
  · have hh := div_le_div_of_nonneg_right hder (by positivity : (0:ℝ)≤2*k*S*r^3)
    convert hh using 1 <;> field_simp <;> ring

#print axioms root_scalar_bounds
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
