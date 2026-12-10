module

public import CatalanCore.Uniform.Decay.Machine.RH.Ends

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- The interval permutations connect all four sheets. -/
theorem sheet_connected (S : Fin 4 → Prop)
    (h : ∀ (I : Fin 9) (k : Fin 4), S k ↔ S (Ends.sheet I k))
    (h0 : S 0) : ∀ k, S k := by
  have h1 : S 1 := (h 3 0).mp h0
  have h2 : S 2 := (h 1 0).mp h0
  have h3 : S 3 := (h 4 2).mp h2
  intro k
  fin_cases k <;> assumption

/-- Equality above a real point determines the analytic germs there. -/
theorem analyticAt_eventuallyEq_of_above {F G : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ)) (hG : AnalyticAt ℂ G (x : ℂ))
    (h : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → F z = G z) :
    F =ᶠ[𝓝 (x : ℂ)] G := by
  apply (hF.frequently_eq_iff_eventually_eq hG).mp
  rw [Filter.frequently_iff]
  intro p hp
  have hp' : ∀ᶠ z in 𝓝 (x : ℂ), z ≠ (x : ℂ) → z ∈ p :=
    eventually_nhdsWithin_iff.mp hp
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.mp (h.and hp')
  let z : ℂ := (x : ℂ) + (r / 2 : ℂ) * Complex.I
  have hz : 0 < z.im := by dsimp [z]; simp; linarith
  have hdist : dist z (x : ℂ) < r := by
    simp [z, dist_eq_norm, norm_mul, abs_of_pos hr]
    linarith
  have hne : z ≠ (x : ℂ) := by intro heq; simpa [heq] using hz
  exact ⟨z, (hrp hdist).2 hne, (hrp hdist).1 hz⟩

/-- Every neighbourhood of a real point meets the lower half-plane. -/
theorem exists_below_of_eventually {P : ℂ → Prop} {x : ℝ}
    (h : ∀ᶠ z in 𝓝 (x : ℂ), P z) : ∃ z, z.im < 0 ∧ P z := by
  obtain ⟨r, hr, hrp⟩ := Metric.eventually_nhds_iff.mp h
  let z : ℂ := (x : ℂ) - (r / 2 : ℂ) * Complex.I
  have hz : z.im < 0 := by dsimp [z]; simp; linarith
  refine ⟨z, hz, hrp ?_⟩
  have hn : ‖z - (x : ℂ)‖ = r / 2 := by simp [z, norm_mul, abs_of_pos hr]
  rw [dist_eq_norm, hn]
  linarith

/-- Vanishing on the lower side of one real neighbourhood determines a holomorphic
function throughout the lower half-plane. -/
theorem eqOn_zero_below_of_eventually {f : ℂ → ℂ} {x : ℝ}
    (hf : DifferentiableOn ℂ f {z | z.im < 0})
    (h : ∀ᶠ z in 𝓝 (x : ℂ), z.im < 0 → f z = 0) :
    EqOn f 0 {z | z.im < 0} := by
  obtain ⟨z, hz, hzh⟩ := exists_below_of_eventually (eventually_eventually_nhds.mpr h)
  apply (hf.analyticOnNhd (isOpen_lt Complex.continuous_im continuous_const)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_lt 0).isPreconnected hz
  filter_upwards [hzh, (isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz] with y hy hyim
  exact hy hyim

/-- Analytic germs agreeing along a set accumulating at the centre agree in a neighbourhood. -/
theorem analyticAt_eventuallyEq_of_closure {F G : ℂ → ℂ} {x : ℂ} {U : Set ℂ}
    (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x)
    (hx : x ∈ closure U) (hxU : x ∉ U)
    (h : ∀ᶠ z in 𝓝 x, z ∈ U → F z = G z) : F =ᶠ[𝓝 x] G := by
  apply (hF.frequently_eq_iff_eventually_eq hG).mp
  rw [Filter.frequently_iff]
  intro p hp
  have hp' : ∀ᶠ z in 𝓝 x, z ≠ x → z ∈ p := eventually_nhdsWithin_iff.mp hp
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (h.and hp')
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hx V hVo hxV
  have hzx : z ≠ x := by rintro rfl; exact hxU hzU
  exact ⟨z, (hV hzV).2 hzx, (hV hzV).1 hzU⟩

/-- Local vanishing along an open connected set propagates from any point in its closure. -/
theorem eqOn_zero_of_eventually_at_closure {f : ℂ → ℂ} {x : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ closure U)
    (hf : DifferentiableOn ℂ f U)
    (h : ∀ᶠ z in 𝓝 x, z ∈ U → f z = 0) : EqOn f 0 U := by
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (eventually_eventually_nhds.mpr h)
  obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.mp hx V hVo hxV
  apply (hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hzU
  filter_upwards [hV hzV, hU.mem_nhds hzU] with y hy hyU
  exact hy hyU

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero


