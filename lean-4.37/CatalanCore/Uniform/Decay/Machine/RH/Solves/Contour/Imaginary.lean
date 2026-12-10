module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Angle
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Real
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CurvePhase
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def coefficient (P : Parameters) (a : Fin 4) : ℝ :=
  (![P.g0 / P.n0, -(P.g0 / P.n0), 0, 0] : Fin 4 → ℝ) a

/-- Removing the elementary preimage argument leaves imaginary derivative Im y_a. -/
noncomputable def imaginary {P : Parameters} (C : Curve P) (a : Fin 4) (x : ℝ) : ℝ :=
  (C.g a x).im - coefficient P a * angle x

theorem continuous_imaginary {P : Parameters} (C : Curve P) (a : Fin 4) :
    Continuous (imaginary C a) := by
  have hg : Continuous (fun x : ℝ => C.g a x) := by
    exact continuousOn_univ.mp ((C.g_cont a).comp Complex.continuous_ofReal.continuousOn (by intro x _; simp))
  exact (Complex.continuous_im.comp hg).sub (continuous_const.mul continuous_angle)

theorem hasDerivAt_imaginary {P : Parameters} (C : Curve P) {I : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval I) (hm : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1) (a : Fin 4) :
    HasDerivAt (imaginary C a) (C.y a x).im x := by
  have hc (r : ℝ) (z : ℂ) : ((r : ℂ) / z).im = r * (1 / z).im := by
    simp [div_eq_mul_inv,Complex.mul_im]
  have hreal (r y : ℝ) : ((r : ℂ) / (y : ℂ)).im = 0 := by simp
  have hreal1 (r : ℝ) : ((r : ℂ) / ((x : ℂ)-1)).im = 0 := by
    rw [show (x : ℂ)-1 = ((x-1 : ℝ) : ℂ) by push_cast; rfl]
    exact hreal r (x-1)
  have hcorr : (SimpleEnd.correction P Beta.sq a x).im = coefficient P a * (1 / Beta.sq (x : ℂ)).im := by
    fin_cases a <;> dsimp [SimpleEnd.correction,coefficient]
    · rw [hc,hreal1,hreal]
      ring
    · rw [hc,hreal1,hreal]
      ring
    · simp
    · rw [hreal,hreal1]
      ring
  have hg : HasDerivAt (fun t : ℝ => C.g a t)
      (C.y a x + SimpleEnd.correction P Beta.sq a x) x := C.hasDerivAt_real_g hx hm h0 h1 a
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg
  have hi : HasDerivAt (fun t : ℝ => (C.g a t).im)
      (C.y a x + SimpleEnd.correction P Beta.sq a x).im x := by convert! hd using 1
  have hh := hi.sub ((hasDerivAt_angle hm h1).const_mul (coefficient P a))
  convert! hh using 1
  rw [Complex.add_im,hcorr]
  ring

/-- A continuous function with zero derivative except possibly at zero is constant on a segment. -/
theorem eq_on_Icc_except_zero {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  by_cases ha : 0 ≤ a
  · apply eq_on_Icc_of_hasDerivAt_zero hc
    intro x hx; exact hd x hx (ne_of_gt (lt_of_le_of_lt ha hx.1))
  by_cases hb : b ≤ 0
  · apply eq_on_Icc_of_hasDerivAt_zero hc
    intro x hx; exact hd x hx (ne_of_lt (lt_of_lt_of_le hx.2 hb))
  have ha0 : a < 0 := lt_of_not_ge ha
  have hb0 : 0 < b := lt_of_not_ge hb
  have hleft : ∀ x ∈ Icc a 0, f x = f a :=
    eq_on_Icc_of_hasDerivAt_zero (hc.mono (Icc_subset_Icc_right hb0.le))
      (fun x hx => hd x ⟨hx.1, lt_trans hx.2 hb0⟩ (ne_of_lt hx.2))
  have hright : ∀ x ∈ Icc 0 b, f x = f 0 :=
    eq_on_Icc_of_hasDerivAt_zero (hc.mono (Icc_subset_Icc_left ha0.le))
      (fun x hx => hd x ⟨lt_trans ha0 hx.1, hx.2⟩ (ne_of_gt hx.1))
  intro x hx
  by_cases hx0 : x ≤ 0
  · exact hleft x ⟨hx.1, hx0⟩
  · exact (hright x ⟨(lt_of_not_ge hx0).le, hx.2⟩).trans (hleft 0 ⟨ha0.le, le_rfl⟩)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
