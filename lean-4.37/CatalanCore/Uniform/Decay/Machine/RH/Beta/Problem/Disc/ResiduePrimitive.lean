module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Root

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex

noncomputable def upperLog (z : ℂ) : ℂ := Complex.log (-Complex.I*z) + Complex.I*(Real.pi/2)
def upperDomain : Set ℂ := rootDomain ∩ {z | -Complex.I*z ∈ Complex.slitPlane}
noncomputable def residuePrimitive (z : ℂ) : ℂ := upperLog z - Complex.log (1 + root z)

theorem upperDomain_open : IsOpen upperDomain :=
  rootDomain_open.inter (Complex.isOpen_slitPlane.preimage (by fun_prop))

theorem upperLog_hasDerivAt {z : ℂ} (hz : -Complex.I*z ∈ Complex.slitPlane) :
    HasDerivAt upperLog z⁻¹ z := by
  have hn := Complex.slitPlane_ne_zero hz
  have hzn : z ≠ 0 := by intro h; simp [h] at hn
  have h := (((hasDerivAt_id z).const_mul (-Complex.I)).clog hz).add_const (Complex.I*(Real.pi/2))
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp [hzn]

theorem residuePrimitive_hasDerivAt {z : ℂ} (hz : z ∈ upperDomain) :
    HasDerivAt residuePrimitive (1 / (z*root z)) z := by
  have hp : 1 + root z ∈ Complex.slitPlane := by
    left
    change 0 < 1 + (root z).re
    linarith [root_re_pos hz.1]
  have hn := Complex.slitPlane_ne_zero hp
  have hzn : z ≠ 0 := by
    intro h
    have := Complex.slitPlane_ne_zero hz.2
    simp [h] at this
  have h := (upperLog_hasDerivAt hz.2).sub (((root_hasDerivAt hz.1).const_add 1).clog hp)
  convert h using 1
  · rfl
  · change 1 / (z*root z) = z⁻¹ - (-z/root z)/(1+root z)
    field_simp [hzn, root_ne_zero hz.1, hn]
    linear_combination -(root_sq z)

theorem upperLog_of_real_pos {x : ℝ} (hx : 0 < x) :
    upperLog (x:ℂ) = (Real.log x : ℂ) := by
  rw [upperLog, Complex.log_mul_ofReal x hx (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
  push_cast
  ring

theorem upperLog_of_real_neg {x : ℝ} (hx : x < 0) :
    upperLog (x:ℂ) = (Real.log (-x) : ℂ) + Complex.I*Real.pi := by
  have he : -Complex.I*(x:ℂ) = Complex.I*((-x:ℝ):ℂ) := by push_cast; ring
  rw [upperLog, he, Complex.log_mul_ofReal (-x) (by linarith) Complex.I Complex.I_ne_zero, Complex.log_I]
  push_cast
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
