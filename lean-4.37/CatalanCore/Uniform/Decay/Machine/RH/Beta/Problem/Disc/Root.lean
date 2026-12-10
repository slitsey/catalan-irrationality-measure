module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex

/-- Domain of the branch of the square root used by the density. -/
def rootDomain : Set ℂ := {z | 1 - z ^ 2 ∈ Complex.slitPlane}
noncomputable def root (z : ℂ) : ℂ := (1 - z ^ 2) ^ (1 / 2 : ℂ)

theorem rootDomain_open : IsOpen rootDomain :=
  Complex.isOpen_slitPlane.preimage (by fun_prop)

theorem root_sq (z : ℂ) : root z ^ 2 = 1 - z ^ 2 := by
  dsimp [root]
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem root_ne_zero {z : ℂ} (hz : z ∈ rootDomain) : root z ≠ 0 := by
  intro h
  have := root_sq z
  rw [h, zero_pow (by decide)] at this
  exact Complex.slitPlane_ne_zero hz this.symm

theorem root_re_pos {z : ℂ} (hz : z ∈ rootDomain) : 0 < (root z).re := by
  have hn := Complex.slitPlane_ne_zero hz
  have ha : (1 - z ^ 2).arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hz)
  have hc : 0 < Real.cos ((1 - z ^ 2).arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg (1-z^2)], by linarith⟩
  dsimp [root]
  rw [Complex.cpow_def_of_ne_zero hn, Complex.exp_re]
  have he : (Complex.log (1-z^2) * (1/2:ℂ)).im = (1-z^2).arg / 2 := by
    simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
  rw [he]
  exact mul_pos (Real.exp_pos _) hc
theorem root_hasDerivAt {z : ℂ} (hz : z ∈ rootDomain) :
    HasDerivAt root (-z / root z) z := by
  have hb : HasDerivAt (fun x : ℂ => 1-x^2) (-2*z) z := by
    convert (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).pow 2) using 1 <;> try rfl
    norm_num
  have h := hb.cpow_const (c := (1/2:ℂ)) hz
  change HasDerivAt (fun x : ℂ => (1-x^2)^(1/2:ℂ)) (-z / root z) z
  convert h using 1
  have he : (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) := by norm_num
  rw [he, Complex.cpow_neg]
  dsimp [root]
  ring
theorem root_continuousOn : ContinuousOn root rootDomain :=
  fun _ hz => (root_hasDerivAt hz).continuousAt.continuousWithinAt

theorem mem_rootDomain_of_nonreal {z : ℂ} (hz : z.im ≠ 0) : z ∈ rootDomain := by
  change 0 < (1-z^2).re ∨ (1-z^2).im ≠ 0
  by_cases hx : z.re = 0
  · left; simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re, hx]; nlinarith [sq_nonneg z.im]
  · right
    simp only [Complex.sub_im, Complex.one_im, pow_two, Complex.mul_im]
    intro h
    have : z.re * z.im = 0 := by linarith
    exact (mul_ne_zero hx hz) this

theorem rootDomain_conj {z : ℂ} (hz : z ∈ rootDomain) : starRingEnd ℂ z ∈ rootDomain := by
  change 0 < (1-(starRingEnd ℂ z)^2).re ∨ (1-(starRingEnd ℂ z)^2).im ≠ 0
  change 0 < (1-z^2).re ∨ (1-z^2).im ≠ 0 at hz
  simp only [Complex.sub_re, Complex.sub_im, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im] at hz ⊢
  rcases hz with hz | hz
  · left; nlinarith [hz]
  · right
    intro h
    apply hz
    nlinarith

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof