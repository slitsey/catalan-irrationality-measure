module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.IntegerPhase
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem row_band_imaginary {P : Parameters} (C : Curve P) (I : Fin 9)
    (hI : I = 1 ∨ I = 7) {x : ℝ} (hx : x ∈ C.interval I) :
    ∃ m : ℤ, (C.g 1 x).im = 0 ∧ (C.g 3 x).im = -(m : ℝ)*Real.pi ∧
      (C.g 0 x).im+(C.g 2 x).im = (m : ℝ)*Real.pi := by
  have h0 := g_im_sums C I x hx 0
  have h1 := g_im_sums C I x hx 1
  have h3 := g_im_sums C I x hx 3
  rcases hI with rfl | rfl
  · have ha := angle_negative_ray hx.2
    simp [sums,Ends.sheet,Equiv.swap_apply_def,coefficient,ha] at h0 h1 h3
    refine ⟨1,?_,?_,?_⟩ <;> push_cast <;> linarith
  · have hx1 : 1 < x := lt_trans C.order.2.2.2.2.2.2.1 hx.1
    have ha := angle_positive_ray hx1
    simp [sums,Ends.sheet,Equiv.swap_apply_def,coefficient,ha] at h0 h1 h3
    refine ⟨0,?_,?_,?_⟩ <;> push_cast <;> linarith

theorem row_band_outer_relations {P : Parameters} (C : Curve P) (j : ℕ) (I : Fin 9)
    (hI : I = 1 ∨ I = 7) {x : ℝ} (hx : x ∈ C.interval I) :
    outerSide C j false x 1 1 = outerSide C j true x 1 1 ∧
    outerSide C j false x 3 3 = outerSide C j true x 3 3 ∧
    outerSide C j false x 0 0 * outerSide C j false x 2 2 =
      outerSide C j true x 0 0 * outerSide C j true x 2 2 := by
  obtain ⟨m,h1,h3,h02⟩ := row_band_imaginary C I hI hx
  have he1 : Complex.exp ((P.n0*j : ℝ)*star (C.g 1 x)) = Complex.exp ((P.n0*j : ℝ)*C.g 1 x) := by
    simpa only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] using
      exp_star_eq_integer_pi (P.n0*j) (C.g 1 x) 0 (by simpa using h1)
  have he3 : Complex.exp ((P.n0*j : ℝ)*star (C.g 3 x)) = Complex.exp ((P.n0*j : ℝ)*C.g 3 x) := by
    simpa only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] using
      exp_star_eq_integer_pi (P.n0*j) (C.g 3 x) (-m) (by simpa using h3)
  have he02 := exp_star_pair_integer_pi (P.n0*j) (C.g 0 x) (C.g 2 x) m h02
  simp only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] at he02
  refine ⟨?_,?_,?_⟩
  · simpa [outerSide] using congrArg (fun z : ℂ => z*freePhase C j) he1
  · simpa [outerSide] using he3
  · simpa [outerSide] using he02

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

