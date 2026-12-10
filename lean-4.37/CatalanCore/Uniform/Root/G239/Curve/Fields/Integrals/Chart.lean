module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HalfPower
public import CatalanCore.Uniform.Decay.Machine.Lowner.ConvexTransport
public import Mathlib.Topology.ExtendFrom

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex

 theorem halfPower_upper {z : ℂ} (hz : 0 < z.im) :
    0 < (z^(1/2 : ℂ)).re ∧ 0 < (z^(1/2 : ℂ)).im := by
  have hn : |z.re| < ‖z‖ := Complex.abs_re_lt_norm.mpr (ne_of_gt hz)
  have hr : 0 < (‖z‖+z.re)/2 := by linarith [neg_abs_le z.re]
  have hi : 0 < (‖z‖-z.re)/2 := by linarith [le_abs_self z.re]
  simp only [one_div,Complex.cpow_inv_two_re,Complex.cpow_inv_two_im_eq_sqrt hz.le]
  exact ⟨Real.sqrt_pos.mpr hr,Real.sqrt_pos.mpr hi⟩

 theorem halfPower_sq (z : ℂ) : (z^(1/2 : ℂ))^2=z := by
  simpa only [one_div] using Complex.cpow_ofNat_inv_pow z 2

#print axioms halfPower_upper
end CatalanCore.Uniform.Root.G239.Curve
