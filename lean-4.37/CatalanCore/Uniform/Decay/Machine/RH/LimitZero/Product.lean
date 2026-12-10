module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Nonzero

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Equality on a real neighbourhood determines complex analytic germs. -/
theorem analyticAt_eventuallyEq_of_real {F G : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ)) (hG : AnalyticAt ℂ G (x : ℂ))
    (h : ∀ᶠ y : ℝ in 𝓝 x, F y = G y) : F =ᶠ[𝓝 (x : ℂ)] G := by
  have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa using hy
  apply (hF.frequently_eq_iff_eventually_eq hG).mp
  exact ht.frequently ((h.filter_mono nhdsWithin_le_nhds).frequently)

/-- A finite product of nonzero analytic functions is not identically zero on a
nonempty connected open set. -/
theorem product_not_identically_zero {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) {U : Set ℂ} (hc : IsPreconnected U) (hne : U.Nonempty)
    (hf : ∀ k ∈ s, AnalyticOnNhd ℂ (f k) U)
    (hn : ∀ k ∈ s, ¬EqOn (f k) 0 U) :
    ¬EqOn (fun z => ∏ k ∈ s, f k z) 0 U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    obtain ⟨z, hz⟩ := hne
    have hh := h hz
    simpa using hh
  | @insert k s hks ih =>
    intro h
    have hs : AnalyticOnNhd ℂ (fun z => ∏ j ∈ s, f j z) U :=
      Finset.analyticOnNhd_fun_prod s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hm : ∀ z ∈ U, f k z * (∏ j ∈ s, f j z) = 0 := by
      intro z hz
      simpa [Finset.prod_insert hks] using h hz
    rcases (hf k (Finset.mem_insert_self _ _)).eq_zero_or_eq_zero_of_mul_eq_zero hs hm hc with hk | hp
    · exact hn k (Finset.mem_insert_self _ _) hk
    · exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hn j (Finset.mem_insert_of_mem hj)) hp

/-- The four-component product is nonzero somewhere in the upper half-plane. -/
theorem exists_product_ne_zero_above (e : Ends) (v : ℤ)
    (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hf : e.LimitRow v w f) (h0 : ∃ z k, z.im ≠ 0 ∧ f k z ≠ 0) :
    ∃ z : ℂ, 0 < z.im ∧ ∏ k, f k z ≠ 0 := by
  have hn := (component_not_identically_zero e v w f hw hf h0).1
  have hp := product_not_identically_zero Finset.univ f
    (convex_halfSpace_im_gt 0).isPreconnected ⟨Complex.I, by simp⟩
    (fun k _ => ((hf.holo k).mono (fun _ hz => ne_of_gt hz)).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_im)) (fun k _ => hn k)
  simpa only [EqOn, Pi.zero_apply, not_forall, exists_prop, mem_setOf_eq, ne_eq] using hp

/-- The product of the weights is constant in a complex neighbourhood of each
interior point of an interval. -/
theorem product_weights_eventually_constant (e : Ends)
    (w : Fin 9 → Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (I : Fin 9) (x : ℝ) (hx : x ∈ e.interval I) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᶠ z in 𝓝 (x : ℂ), ∏ k, w I k z = c := by
  obtain ⟨c, hc, hcx⟩ := hprod I
  refine ⟨c, hc, ?_⟩
  apply analyticAt_eventuallyEq_of_real
    (Finset.analyticAt_fun_prod Finset.univ (fun k _ => (hw I x hx k).1)) analyticAt_const
  have ho : IsOpen (e.interval I) := by fin_cases I <;> simp [Ends.interval, isOpen_Iio, isOpen_Ioo, isOpen_Ioi]
  filter_upwards [ho.mem_nhds hx] with y hy
  exact hcx y hy

/-- The product continues across every interval up to a constant of modulus one. -/
theorem product_jump (e : Ends) (v : ℤ)
    (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hf : e.LimitRow v w f) (I : Fin 9) (x : ℝ) (hx : x ∈ e.interval I) :
    ∃ (F : ℂ → ℂ) (c : ℂ), AnalyticAt ℂ F x ∧ ‖c‖ = 1 ∧
      ∀ᶠ z in 𝓝 (x : ℂ),
        (0 < z.im → ∏ k, f k z = F z) ∧
        (z.im < 0 → (∏ k, f k z) * c = F z) := by
  classical
  choose F hF hFeq using hf.jump I x hx
  obtain ⟨c, hc, hcw⟩ := product_weights_eventually_constant e w hw hprod I x hx
  refine ⟨fun z => ∏ k, F k z, c, Finset.analyticAt_fun_prod Finset.univ (fun k _ => hF k), hc, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hFeq, hcw] with z hz hzw
  constructor
  · intro hzpos
    exact Finset.prod_congr rfl fun k _ => (hz k).1 hzpos
  · intro hzneg
    calc
      (∏ k, f k z) * c = (∏ k, f (Ends.sheet I k) z) * (∏ k, w I k z) := by
        rw [Equiv.prod_comp (Ends.sheet I) (fun k => f k z), hzw]
      _ = ∏ k, f (Ends.sheet I k) z * w I k z := (Finset.prod_mul_distrib).symm
      _ = _ := Finset.prod_congr rfl fun k _ => (hz k).2 hzneg

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

