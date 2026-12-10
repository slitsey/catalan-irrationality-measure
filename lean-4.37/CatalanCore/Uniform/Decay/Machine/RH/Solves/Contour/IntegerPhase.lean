module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PhaseSums
@[expose] public section
set_option autoImplicit false
open Complex
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem exp_star_integer_pi (n : ℕ) (z : ℂ) (m : ℤ) (hm : z.im = (m : ℝ)*Real.pi) :
    Complex.exp ((n : ℂ)*(star z-z)) = 1 := by
  have he : (n : ℂ)*(star z-z) = (-(n : ℤ)*m : ℤ)*(2*(Real.pi : ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.star_def,Complex.mul_re,Complex.mul_im,hm] <;> push_cast <;> ring
  rw [he]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem exp_star_eq_integer_pi (n : ℕ) (z : ℂ) (m : ℤ) (hm : z.im = (m : ℝ)*Real.pi) :
    Complex.exp ((n : ℂ)*star z) = Complex.exp ((n : ℂ)*z) := by
  have h := exp_star_integer_pi n z m hm
  rw [mul_sub,Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h
  exact h

theorem exp_star_pair_integer_pi (n : ℕ) (z w : ℂ) (m : ℤ)
    (hm : z.im+w.im = (m : ℝ)*Real.pi) :
    Complex.exp ((n : ℂ)*star z)*Complex.exp ((n : ℂ)*star w) =
      Complex.exp ((n : ℂ)*z)*Complex.exp ((n : ℂ)*w) := by
  rw [← Complex.exp_add,← Complex.exp_add,← mul_add,← mul_add,← star_add]
  exact exp_star_eq_integer_pi n (z+w) m hm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
