module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.IntegerPhase
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem exp_star_shift_pi (n : ℕ) (z : ℂ) (b : ℝ) (m : ℤ)
    (hm : z.im = b+(m : ℝ)*Real.pi) :
    Complex.exp ((n : ℂ)*(star z-z)) = Complex.exp ((-2*(n : ℝ)*b : ℝ)*Complex.I) := by
  have he : (n : ℂ)*(star z-z) = ((-2*(n : ℝ)*b : ℝ) : ℂ)*Complex.I +
      (-(n : ℤ)*m : ℤ)*(2*(Real.pi : ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [Complex.star_def,Complex.mul_re,Complex.mul_im,hm] <;> push_cast <;> ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem g3_im_integer {P : Parameters} (C : Curve P) (I : Fin 9) (hI : I ≠ 4)
    {x : ℝ} (hx : x ∈ C.interval I) : ∃ m : ℤ, (C.g 3 x).im = (m : ℝ)*Real.pi := by
  have hs := g_im_sums C I x hx 3
  fin_cases I <;> simp [sums,Ends.sheet,Equiv.swap_apply_def,coefficient] at hs hI
  all_goals first | (refine ⟨-1,?_⟩; push_cast; linarith) | (refine ⟨0,?_⟩; push_cast; linarith)

theorem third_diagonal_phase {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9) (hI : I ≠ 4)
    {x : ℝ} (hx : x ∈ C.interval I) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 3 x)-C.g 3 x)) = 1 := by
  obtain ⟨m,hm⟩ := g3_im_integer C I hI hx
  simpa only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] using exp_star_integer_pi (P.n0*j) (C.g 3 x) m hm

theorem second_diagonal_phase {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 2 ∨ I = 3 ∨ I = 5 ∨ I = 6) {x : ℝ} (hx : x ∈ C.interval I) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 x)-C.g 2 x)) = gapPhase C j ^ 2 := by
  have hs := g_im_sums C I x hx 2
  have him : ∃ m : ℤ, (C.g 2 x).im = (C.g 2 ((1+C.m₁)/2)).im+(m : ℝ)*Real.pi := by
    rcases hI with rfl | rfl | rfl | rfl <;>
      simp [sums,Ends.sheet,Equiv.swap_apply_def,coefficient,imaginary] at hs
    all_goals first | (refine ⟨1,?_⟩; push_cast; linarith) | (refine ⟨0,?_⟩; push_cast; linarith)
  obtain ⟨m,hm⟩ := him
  have he := exp_star_shift_pi (P.n0*j) (C.g 2 x) (C.g 2 ((1+C.m₁)/2)).im m hm
  simp only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] at he
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [he,gapPhase,← Complex.exp_natCast_mul 2]
  congr 1
  push_cast
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

