module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Basic

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Every interval between successive ends is nonempty. -/
theorem interval_nonempty (e : Ends) (I : Fin 9) : (e.interval I).Nonempty := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  fin_cases I <;> simp [Ends.interval] <;> linarith

/-- An identically zero sheet on one side is exactly an identically zero exchanged
sheet on the other side. -/
theorem jump_zero_iff (e : Ends) (v : ℤ) (w : Fin 9 → Fin 4 → ℂ → ℂ)
    (f : Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hf : e.LimitRow v w f) (I : Fin 9) (k : Fin 4) :
    EqOn (f k) 0 {z | 0 < z.im} ↔
      EqOn (f (Ends.sheet I k)) 0 {z | z.im < 0} := by
  obtain ⟨x, hx⟩ := interval_nonempty e I
  obtain ⟨F, hF, hFeq⟩ := hf.jump I x hx k
  have hu : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
    simp [Complex.closure_setOfPred_lt_im]
  have hl : (x : ℂ) ∈ closure {z : ℂ | z.im < 0} := by
    simp [Complex.closure_setOfPred_im_lt]
  have hfu : DifferentiableOn ℂ (f k) {z | 0 < z.im} :=
    (hf.holo k).mono fun _ hz => ne_of_gt hz
  have hfl : DifferentiableOn ℂ (f (Ends.sheet I k)) {z | z.im < 0} :=
    (hf.holo _).mono fun _ hz => ne_of_lt hz
  constructor
  · intro h0
    have hF0 : F =ᶠ[𝓝 (x : ℂ)] 0 := by
      apply analyticAt_eventuallyEq_of_above hF analyticAt_const
      filter_upwards [hFeq] with z hz
      intro hzpos
      rw [← hz.1 hzpos]
      exact h0 hzpos
    apply eqOn_zero_of_eventually_at_closure (isOpen_lt Complex.continuous_im continuous_const)
      (convex_halfSpace_im_lt 0).isPreconnected hl hfl
    filter_upwards [hFeq, hF0, (hw I x hx k).1.continuousAt.eventually_ne (hw I x hx k).2] with z hz hz0 hzw
    intro hzneg
    exact (mul_eq_zero.mp ((hz.2 hzneg).trans hz0)).resolve_right hzw
  · intro h0
    have hF0 : F =ᶠ[𝓝 (x : ℂ)] 0 := by
      apply analyticAt_eventuallyEq_of_closure hF analyticAt_const hl (by simp)
      filter_upwards [hFeq] with z hz
      intro hzneg
      change F z = 0
      rw [← hz.2 hzneg]
      have hh : f (Ends.sheet I k) z = 0 := h0 hzneg
      rw [hh, zero_mul]
    apply eqOn_zero_of_eventually_at_closure (isOpen_lt continuous_const Complex.continuous_im)
      (convex_halfSpace_im_gt 0).isPreconnected hu hfu
    filter_upwards [hFeq, hF0] with z hz hz0
    intro hzpos
    exact (hz.1 hzpos).trans hz0

/-- Nonzero solutions have no component identically zero in either half-plane. -/
theorem component_not_identically_zero (e : Ends) (v : ℤ)
    (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hf : e.LimitRow v w f)
    (h0 : ∃ z k, z.im ≠ 0 ∧ f k z ≠ 0) :
    (∀ k, ¬EqOn (f k) 0 {z | 0 < z.im}) ∧
      (∀ k, ¬EqOn (f k) 0 {z | z.im < 0}) := by
  have hsame (k : Fin 4) : EqOn (f k) 0 {z | 0 < z.im} ↔ EqOn (f k) 0 {z | z.im < 0} := by
    simpa [Ends.sheet] using jump_zero_iff e v w f hw hf 0 k
  have hexch (I : Fin 9) (k : Fin 4) : EqOn (f k) 0 {z | 0 < z.im} ↔
      EqOn (f (Ends.sheet I k)) 0 {z | 0 < z.im} :=
    (jump_zero_iff e v w f hw hf I k).trans (hsame _).symm
  have hall_of_zero (k : Fin 4) (hk : EqOn (f k) 0 {z | 0 < z.im}) :
      ∀ j, EqOn (f j) 0 {z | 0 < z.im} := by
    have hbase : EqOn (f 0) 0 {z | 0 < z.im} := by
      by_contra hn
      have halln := sheet_connected (fun j => ¬EqOn (f j) 0 {z | 0 < z.im})
        (fun I j => not_congr (hexch I j)) hn
      exact halln k hk
    exact sheet_connected _ hexch hbase
  have hn (k : Fin 4) : ¬EqOn (f k) 0 {z | 0 < z.im} := by
    intro hk
    have hall := hall_of_zero k hk
    obtain ⟨z, j, hz, hfj⟩ := h0
    rcases lt_or_gt_of_ne hz with hzneg | hzpos
    · exact hfj ((hsame j).mp (hall j) hzneg)
    · exact hfj (hall j hzpos)
  exact ⟨hn, fun k hk => hn k ((hsame k).mpr hk)⟩

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

