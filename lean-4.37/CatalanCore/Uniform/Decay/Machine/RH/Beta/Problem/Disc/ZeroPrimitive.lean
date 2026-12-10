module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Root

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex

/-- The square root dominates the imaginary part on the slit domain. -/
theorem root_re_sub_im_pos {z : ℂ} (hz : z ∈ rootDomain) :
    0 < (root z).re - z.im := by
  let a := (root z).re
  let b := (root z).im
  let x := z.re
  let y := z.im
  have ha : 0 < a := root_re_pos hz
  have hr : a^2 - b^2 + x^2 - y^2 = 1 := by
    have h := congrArg Complex.re (root_sq z)
    simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re] at h
    dsimp [a,b,x,y]; nlinarith
  have hi : a*b = -(x*y) := by
    have h := congrArg Complex.im (root_sq z)
    simp only [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im] at h
    dsimp [a,b,x,y]; nlinarith
  have he : (a^2-y^2)*(a^2+x^2) = a^2 := by
    calc
      _ = a^2*(a^2-b^2+x^2-y^2)+(a*b)^2-(x*y)^2 := by ring
      _ = a^2 := by rw [hr,hi]; ring
  have hden : 0 < a^2+x^2 := by positivity
  have hp : 0 < a^2-y^2 := (mul_pos_iff_of_pos_right hden).mp (he.symm ▸ sq_pos_of_pos ha)
  change 0 < a-y
  nlinarith [sq_nonneg (a+y)]

noncomputable def zeroPrimitive (z : ℂ) : ℂ := -Complex.I * Complex.log (root z + Complex.I*z)

theorem zeroPrimitive_hasDerivAt {z : ℂ} (hz : z ∈ rootDomain) :
    HasDerivAt zeroPrimitive (1 / root z) z := by
  have hp : root z + Complex.I*z ∈ Complex.slitPlane := by
    left
    simpa using root_re_sub_im_pos hz
  have hn := Complex.slitPlane_ne_zero hp
  have h := (root_hasDerivAt hz).add ((hasDerivAt_id z).const_mul Complex.I)
  have hh := (h.clog hp).const_mul (-Complex.I)
  convert hh using 1
  · rfl
  · have hr := root_sq z
    have hI : Complex.I^2 = -1 := Complex.I_sq
    simp only [Pi.add_apply, id_eq, mul_one]
    field_simp [root_ne_zero hz,hn]
    linear_combination (root z)*hI

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
