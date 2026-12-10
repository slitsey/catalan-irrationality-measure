module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Germ
public import Mathlib.Analysis.Calculus.Deriv.Star
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
@[expose] public section
set_option autoImplicit false
open Filter Topology Complex Set
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def reflectedScalar (f : ℂ → ℂ) (z : ℂ) : ℂ := star (f (star z))

theorem analyticAt_reflectedScalar {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (star z)) :
    AnalyticAt ℂ (reflectedScalar f) z := by
  unfold reflectedScalar
  apply analyticAt_iff_eventually_differentiableAt.mpr
  have he := continuous_star.continuousAt.tendsto.eventually hf.eventually_analyticAt
  filter_upwards [he] with w hw
  simpa [reflectedScalar,Complex.star_def,Function.comp_def] using hw.differentiableAt.conj_conj

theorem primitive_two_germs {P : CatalanMeasure.Parametric.Parameters} (C : Curve P)
    {I : Fin 9} {x : ℝ} (hx : x ∈ C.interval I) (hm : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (a : Fin 4) :
    ∃ G H : ℂ → ℂ, AnalyticAt ℂ G x ∧ AnalyticAt ℂ H x ∧
      G x = C.g a x ∧ H x = star (C.g a x) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → G z = phase C a z) ∧
      (∀ᶠ z in 𝓝 (x : ℂ), z.im < 0 → H z = phase C a z) ∧ H = reflectedScalar G := by
  obtain ⟨G,hG,hGx,heG⟩ := primitive_germ C hx hm h0 h1 a
  refine ⟨G,reflectedScalar G,hG,?_,hGx,?_,?_,?_,rfl⟩
  · apply analyticAt_reflectedScalar
    simpa using hG
  · simpa [reflectedScalar] using congrArg star hGx
  · filter_upwards [heG] with z hz hi
    rw [phase,if_pos hi]
    exact hz hi
  · have ht : Tendsto (star : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
      simpa using continuous_star.tendsto (x : ℂ)
    have he := ht.eventually heG
    filter_upwards [he] with z hz hi
    have hs : 0 ≤ (star z).im := by simpa using neg_nonneg.mpr hi.le
    simp only [reflectedScalar,hz hs,phase,not_le.mpr hi,ite_false]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof



