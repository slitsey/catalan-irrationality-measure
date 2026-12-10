module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Primitive
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LensPrimitive

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Metric Complex
open CatalanMeasure.Parametric

/-- An analytic differential extends its primitive across an ordinary upper boundary point. -/
theorem exists_analytic_upper_extension {e : ℝ} {f F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F (e : ℂ))
    (hfc : ∀ᶠ z in 𝓝 (e : ℂ), 0 ≤ z.im → ContinuousWithinAt f {v | 0 ≤ v.im} z)
    (hder : ∀ᶠ z in 𝓝 (e : ℂ), 0 < z.im → HasDerivAt f (F z) z) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (e : ℂ) ∧ (deriv G =ᶠ[𝓝 (e : ℂ)] F) ∧
      ∀ᶠ z in 𝓝 (e : ℂ), 0 ≤ z.im → f z = G z := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hF.eventually_analyticAt.and (hder.and hfc))
  let U : Set ℂ := ball (e : ℂ) r ∩ {z | 0 < z.im}
  let V : Set ℂ := ball (e : ℂ) r ∩ {z | 0 ≤ z.im}
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_ball (e : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hVcl : V ⊆ closure U := by
    intro z hz
    apply isOpen_ball.inter_closure
    exact ⟨hz.1, by simpa only [Complex.closure_setOfPred_lt_im] using hz.2⟩
  obtain ⟨G, hG, heq, hD⟩ := exists_analytic_extension_of_derivative
    (f := f) (F := F) (U := U) (V := V) hr
    (fun z hz => (hb hz).1.differentiableAt.differentiableWithinAt) hUo hUc
    (fun z hz => ⟨hz.1, show 0 ≤ z.im from hz.2.le⟩) inter_subset_left hVcl
    (fun z hz => ((hb hz.1).2.2 hz.2).mono inter_subset_right)
    (fun z hz => (hb hz.1).2.1 hz.2)
  refine ⟨G, hG, ?_, ?_⟩
  · filter_upwards [ball_mem_nhds (e : ℂ) hr] with z hz
    exact (hD z hz).deriv
  · filter_upwards [ball_mem_nhds (e : ℂ) hr] with z hz him
    exact heq ⟨hz, him⟩

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The inward derivative of the lens phase is minus the imaginary sheet difference. -/
theorem hasDerivWithinAt_vertical_lensPhase {J : Fin 9} {x : ℝ}
    (hx : x ∈ C.interval J) (hx0 : x ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => C.lensPhase ((x : ℂ) + (t : ℂ) * I))
      (-(C.y 1 x - C.y 0 x).im) (Ici 0) 0 := by
  obtain ⟨F₁, hF₁, he₁⟩ := (C.y_real J x hx hx0 1).1
  obtain ⟨F₀, hF₀, he₀⟩ := (C.y_real J x hx hx0 0).1
  have hfc : ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im →
      ContinuousWithinAt (C.lensPrimitive x) {v | 0 ≤ v.im} z := by
    filter_upwards [eventually_lensPrimitive_log_ratio x] with z hz him
    exact C.continuousWithinAt_lensPrimitive x him hz
  have hdf : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im →
      HasDerivAt (C.lensPrimitive x) (F₁ z - F₀ z) z := by
    filter_upwards [he₁, he₀, eventually_lensPrimitive_log_ratio x] with z hz₁ hz₀ hz him
    simpa only [hz₁ him.le, hz₀ him.le] using C.hasDerivAt_lensPrimitive x him hz
  obtain ⟨G, hG, hDG, heq⟩ := exists_analytic_upper_extension (hF₁.sub hF₀) hfc hdf
  have hv : deriv G x = C.y 1 x - C.y 0 x := by
    rw [hDG.self_of_nhds]
    change F₁ x - F₀ x = C.y 1 x - C.y 0 x
    rw [← he₁.self_of_nhds (by simp), ← he₀.self_of_nhds (by simp)]
  have hdG : HasDerivAt G (C.y 1 x - C.y 0 x) (x : ℂ) := by
    rw [← hv]
    exact hG.differentiableAt.hasDerivAt
  let q : ℝ → ℂ := fun t => (x : ℂ) + (t : ℂ) * I
  have hq : HasDerivAt q I 0 := by
    convert (Complex.ofRealCLM.hasDerivAt.const_mul I).const_add (x : ℂ) using 1
    · ext t
      simp [q, mul_comm]
    · simp
  have hq0 : q 0 = x := by simp [q]
  have hdG' : HasDerivAt G (C.y 1 x - C.y 0 x) (q 0) := hq0.symm ▸ hdG
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hdG'.scomp 0 hq)
  have hreal : HasDerivAt (fun t : ℝ => (G (q t)).re) (-(C.y 1 x - C.y 0 x).im) 0 := by
    convert hh using 1
    · rfl
    · simp [Complex.mul_re, Complex.smul_re]
  have hqT : Tendsto q (𝓝 0) (𝓝 (x : ℂ)) := by simpa only [hq0] using hq.continuousAt.tendsto
  have hevent : (fun t : ℝ => C.lensPhase ((x : ℂ) + (t : ℂ) * I)) =ᶠ[𝓝[Ici 0] 0]
      (fun t : ℝ => (G (q t)).re) := by
    filter_upwards [(hqT.eventually heq).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hpos
    have him : 0 ≤ (q t).im := by simpa [q] using hpos
    change C.lensPhase (q t) = (G (q t)).re
    rw [← ht him, C.re_lensPrimitive x him]
  exact hreal.hasDerivWithinAt.congr_of_eventuallyEq hevent (hevent.self_of_nhdsWithin (by simp))
end Curve
end CatalanCore.Uniform.Decay.Machine.RH


