module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OuterRatios
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem phase_integer_pi {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) (x : ℝ)
    (m : ℤ) (hm : (C.g a x).im = (m : ℝ)*Real.pi) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g a x)-C.g a x)) = 1 := by
  simpa only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] using exp_star_integer_pi (P.n0*j) (C.g a x) m hm

theorem left_exterior_phase {P : Parameters} (C : Curve P) (j : ℕ) {x : ℝ}
    (hx : x ∈ C.interval 0) (a : Fin 4) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g a x)-C.g a x)) = 1 := by
  have hx1 : x < -1 := lt_trans hx C.order.1
  have ha := angle_negative_ray hx1
  have hs := g_im_sums C 0 x hx a
  fin_cases a <;> simp [sums,Ends.sheet,coefficient,ha] at hs
  · exact phase_integer_pi C j 0 x 1 (by push_cast; linarith)
  · exact phase_integer_pi C j 1 x 0 (by push_cast; linarith)
  · exact phase_integer_pi C j 2 x 0 (by push_cast; linarith)
  · exact phase_integer_pi C j 3 x (-1) (by push_cast; linarith)

theorem right_exterior_phase {P : Parameters} (C : Curve P) (j : ℕ) {x : ℝ}
    (hx : x ∈ C.interval 8) (a : Fin 4) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g a x)-C.g a x)) = 1 :=
  phase_integer_pi C j a x 0 (by simpa using g_im_right C x hx a)

theorem positive_gap_first_phase {P : Parameters} (C : Curve P) (j : ℕ) {x : ℝ}
    (hx : x ∈ C.interval 6) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 x)-C.g 0 x)) = (gapPhase C j)⁻¹^2 := by
  have hx1 : 1 < x := hx.1
  have hs := g_im_sums C 6 x hx 0
  have ha := angle_positive_ray hx1
  have hm : (C.g 0 x).im = -(C.g 2 ((1+C.m₁)/2)).im := by
    simp [sums,Ends.sheet,coefficient,imaginary,ha] at hs
    linarith
  have he := exp_star_shift_pi (P.n0*j) (C.g 0 x) (-(C.g 2 ((1+C.m₁)/2)).im) 0 (by simpa using hm)
  simp only [Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast] at he ⊢
  rw [he,gapPhase,← Complex.exp_neg,← Complex.exp_natCast_mul 2]
  congr 1
  push_cast
  ring

theorem positive_gap_second_phase {P : Parameters} (C : Curve P) (j : ℕ) {x : ℝ}
    (hx : x ∈ C.interval 6) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 1 x)-C.g 1 x)) = 1 := by
  have hs := g_im_sums C 6 x hx 1
  have ha := angle_positive_ray hx.1
  have hm : (C.g 1 x).im = 0 := by simp [sums,Ends.sheet,coefficient,ha] at hs; linarith
  exact phase_integer_pi C j 1 x 0 (by simpa using hm)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
