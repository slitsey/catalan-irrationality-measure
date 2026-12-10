module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndDisc
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric

theorem analytic_inverse_germ {f : ℂ → ℂ} {e : ℂ} (hf : AnalyticAt ℂ f e)
    (hfe : f e = 0) (hdf : deriv f e ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = e ∧
      (∀ᶠ w : ℂ in 𝓝 0, f (g w) = w) ∧ (∀ᶠ z : ℂ in 𝓝 e, g (f z) = z) := by
  let g := hf.hasStrictDerivAt.localInverse f (deriv f e) e hdf
  have ha : AnalyticAt ℂ g 0 := by simpa only [hfe] using hf.analyticAt_localInverse hdf
  have hleft : ∀ᶠ z : ℂ in 𝓝 e, g (f z) = z := hf.hasStrictDerivAt.eventually_left_inverse hdf
  have hright : ∀ᶠ w : ℂ in 𝓝 0, f (g w) = w := by
    simpa only [hfe] using hf.hasStrictDerivAt.eventually_right_inverse hdf
  have h0 : g 0 = e := by simpa only [hfe] using hleft.self_of_nhds
  exact ⟨g,ha,h0,hright,hleft⟩

theorem PhaseDisc.image_nonreal {P : CatalanMeasure.Parametric.Parameters} {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (D : PhaseDisc E) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : z.im ≠ 0) : (E.f z).im ≠ 0 := by
  rcases lt_or_gt_of_ne him with hn | hp
  · have hh := D.lower_side hz hn
    cases hr : bandRight k <;> simp only [hr,ite_true,ite_false] at hh
    · exact ne_of_lt hh
    · exact ne_of_gt hh
  · have hh := (D.point z hz).f_side hp
    cases hr : bandRight k <;> simp only [hr,ite_true,ite_false] at hh
    · exact ne_of_gt hh
    · exact ne_of_lt hh

theorem PhaseDisc.preimage_real {P : CatalanMeasure.Parametric.Parameters} {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (D : PhaseDisc E) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : (E.f z).im = 0) : z.im = 0 := by
  by_contra hn
  exact D.image_nonreal hz hn him

theorem PhaseDisc.preimage_lower {P : CatalanMeasure.Parametric.Parameters} {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (D : PhaseDisc E) (hr : bandRight k = true) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) D.radius) (him : (E.f z).im < 0) : 0 < z.im := by
  rcases lt_trichotomy z.im 0 with hn|he|hp
  · have hh := D.lower_side hz hn
    simp only [hr,ite_true] at hh
    linarith
  · have hzR : (z.re : ℂ) = z := by apply Complex.ext <;> simp [he]
    have hh := (D.point z hz).real_axes.1
    rw [hzR] at hh
    linarith
  · exact hp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
