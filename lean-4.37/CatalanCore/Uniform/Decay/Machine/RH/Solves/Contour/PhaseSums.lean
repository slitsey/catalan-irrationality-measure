module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Exponentials
@[expose] public section
set_option autoImplicit false
open Complex Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

/-- The imaginary sums before removing the continuous preimage argument. -/
theorem g_im_sums {P : Parameters} (C : Curve P) (I : Fin 9) (x : ℝ)
    (hx : x ∈ C.interval I) (a : Fin 4) :
    (C.g a x).im + (C.g (Ends.sheet I a) x).im =
      sums (P.g0/P.n0) (imaginary C 2 ((1+C.m₁)/2)) I a +
      (coefficient P a + coefficient P (Ends.sheet I a))*angle x := by
  have h := imaginary_sums C I x hx a
  dsimp only [imaginary] at h ⊢
  linarith

/-- Full normalized exponential factor for a retained sheet entry. -/
theorem sheet_exponential {P : Parameters} (C : Curve P) (j : ℕ)
    (I : Fin 9) (x : ℝ) (hx : x ∈ C.interval I) (a : Fin 4) :
    Complex.exp ((P.n0*j : ℝ) * (star (C.g a x)-C.g (Ends.sheet I a) x)) =
      (Real.exp ((P.n0*j : ℝ)*((C.g a x).re-(C.g (Ends.sheet I a) x).re)) : ℂ) *
      Complex.exp ((-((P.n0*j : ℝ) *
        (sums (P.g0/P.n0) (imaginary C 2 ((1+C.m₁)/2)) I a +
          (coefficient P a + coefficient P (Ends.sheet I a))*angle x)) : ℝ)*Complex.I) := by
  rw [exp_conjugate_sub,g_im_sums C I x hx a]

theorem g_im_right {P : Parameters} (C : Curve P) (x : ℝ) (hx : C.m₂ < x) (a : Fin 4) :
    (C.g a x).im = 0 := by
  have h := imaginary_right C a hx
  have hm : 1 < C.m₂ := lt_trans C.order.2.2.2.2.2.2.1 C.order.2.2.2.2.2.2.2
  have ha := angle_positive_ray (lt_trans hm hx)
  simpa only [imaginary,ha,mul_zero,sub_zero] using h

theorem outerSide_right {P : Parameters} (C : Curve P) (j : ℕ) (x : ℝ) (hx : C.m₂ < x) :
    outerSide C j false x = outerSide C j true x := by
  have hg : ∀ a, star (C.g a x) = C.g a x := by
    intro a
    apply Complex.ext
    · simp
    · simp [Complex.star_def,g_im_right C x hx a]
  simp only [outerSide,Bool.false_eq_true,if_false,if_true,hg]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

