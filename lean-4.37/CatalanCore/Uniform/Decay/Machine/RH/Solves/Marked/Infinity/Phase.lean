module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorPhases
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Phase
public import CatalanCore.Uniform.Decay.Machine.ArcMorera

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex CatalanMeasure.Parametric

noncomputable def exponential {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) (z : ℂ) : ℂ :=
  Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C a z)

theorem exponential_real_match {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) {x : ℝ}
    (hx : x < C.uL ∨ C.m₂ < x) :
    Complex.exp (((P.n0 * j : ℝ) : ℂ) * star (C.g a (x : ℂ))) =
      Complex.exp (((P.n0 * j : ℝ) : ℂ) * C.g a (x : ℂ)) := by
  have hphase : Complex.exp (((P.n0 * j : ℝ) : ℂ) * (star (C.g a x) - C.g a x)) = 1 := by
    rcases hx with hx | hx
    · exact Seams.left_exterior_phase C j hx a
    · exact Seams.right_exterior_phase C j hx a
  calc
    _ = Complex.exp ((((P.n0 * j : ℝ) : ℂ) * (star (C.g a x) - C.g a x)) +
        (((P.n0 * j : ℝ) : ℂ) * C.g a x)) := by congr 1; ring
    _ = _ := by rw [Complex.exp_add, hphase, one_mul]

theorem exponential_continuousOn {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) {R : ℝ}
    (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) : ContinuousOn (exponential C j a) (exterior R) := by
  classical
  have hu : ContinuousOn (fun z => Complex.exp (((P.n0 * j : ℝ) : ℂ) * C.g a z))
      {z : ℂ | 0 ≤ z.im} :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (C.g_cont a))
  have hstar : ContinuousOn (fun z : ℂ => star (C.g a (star z))) {z : ℂ | z.im ≤ 0} := by
    apply continuous_star.comp_continuousOn
    apply (C.g_cont a).comp continuous_star.continuousOn
    intro z hz
    change 0 ≤ (star z : ℂ).im
    simpa only [Complex.star_def, Complex.conj_im] using neg_nonneg.mpr hz
  have hl : ContinuousOn (fun z => Complex.exp (((P.n0 * j : ℝ) : ℂ) * star (C.g a (star z))))
      {z : ℂ | z.im ≤ 0} :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hstar)
  have heqf : exponential C j a = fun z : ℂ =>
      if 0 ≤ z.im then Complex.exp (((P.n0 * j : ℝ) : ℂ) * C.g a z)
      else Complex.exp (((P.n0 * j : ℝ) : ℂ) * star (C.g a (star z))) := by
    funext z
    unfold exponential phase
    split_ifs <;> rfl
  rw [heqf]
  apply ContinuousOn.if
  · intro z hz
    have him : z.im = 0 := by
      simpa only [Complex.frontier_setOfPred_le_im, mem_setOf_eq] using hz.2
    have heq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hx := real_exterior_sides C hL hM (show (z.re : ℂ) ∈ exterior R by rw [← heq]; exact hz.1)
    rw [heq]
    have hs : star (z.re : ℂ) = (z.re : ℂ) := by apply Complex.ext <;> simp
    rw [hs]
    exact (exponential_real_match C j a hx).symm
  · apply hu.mono
    intro z hz
    have hc : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have hh := hz.2
    rwa [hc.closure_eq] at hh
  · apply hl.mono
    intro z hz
    have hc : closure {z : ℂ | ¬0 ≤ z.im} = {z : ℂ | z.im ≤ 0} := by
      simp only [not_le]
      exact Complex.closure_setOfPred_im_lt 0
    have hh := hz.2
    rwa [hc] at hh

theorem exponential_analytic {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) {R : ℝ}
    (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) {z : ℂ} (hz : z ∈ exterior R) :
    AnalyticAt ℂ (exponential C j a) z := by
  have hd : DifferentiableOn ℂ (exponential C j a) (exterior R) := by
    apply CatalanCore.Uniform.Decay.Machine.differentiableOn_of_continuousOn_off_real
      (exterior_open R) (exponential_continuousOn C j a hL hM)
    intro w hw
    change DifferentiableWithinAt ℂ (fun z => Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C a z)) _ w
    exact ((analyticAt_const.mul (ContourProof.phase_analyticAt C a hw.2)).cexp).differentiableAt.differentiableWithinAt
  exact hd.analyticAt ((exterior_open R).mem_nhds hz)

#print axioms exponential_analytic

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
