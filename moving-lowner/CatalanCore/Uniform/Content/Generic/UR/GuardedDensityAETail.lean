module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityReciprocal
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityWF

@[expose] public section

/-! Generic guarded-density compilation with almost-everywhere tail agreement. -/
set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter GuardedDensity MeasureTheory Set

/-- The formula and its emitted tail agree on the physical interval up to a null set. -/
structure GExpr.TailAE (E : GExpr) (X : ℚ) where
  start : ℚ
  period : ℚ
  terms : List RootTailTerm
  start_pos : 0 < start
  period_pos : 0 < period
  start_ge : 1 / X ≤ start
  agrees : E.cont =ᵐ[volume.restrict (Ioo 0 (start : ℝ)⁻¹)]
    guardedTailPhysicalDensity start period (guardedTailEmit start period terms)

structure GExpr.WFAE (E : GExpr) (X : ℚ) extends GExpr.WFCore E X where
  tail : E.TailAE X

def GExpr.Tail.toAE {E : GExpr} {X : ℚ} (h : E.Tail X) : E.TailAE X where
  start := h.start
  period := h.period
  terms := h.terms
  start_pos := h.start_pos
  period_pos := h.period_pos
  start_ge := h.start_ge
  agrees := by
    have hU : (0 : ℝ) < h.start := Rat.cast_pos.mpr h.start_pos
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact ae_of_all _ (fun x hx => by
      have hu : (h.start : ℝ) ≤ x⁻¹ := (le_inv_comm₀ hU hx.1).mpr hx.2.le
      simpa only [guardedTailPhysicalDensity, indicator_of_mem hx, inv_inv] using h.agrees x⁻¹ hu)

def GExpr.WF.toAE {E : GExpr} {X : ℚ} (h : E.WF X) : E.WFAE X where
  toWFCore := h.toWFCore
  tail := h.tail.toAE

noncomputable def GExpr.WFAE.headBound {E : GExpr} {X : ℚ} (h : E.WFAE X) : ℕ :=
  Classical.choose (h.compact (h.tail.start : ℝ)⁻¹
    (inv_pos.mpr (Rat.cast_pos.mpr h.tail.start_pos)))

theorem GExpr.WFAE.headBound_spec {E : GExpr} {X : ℚ} (h : E.WFAE X) :
    ∀ x : ℝ, (h.tail.start : ℝ)⁻¹ ≤ x → x ≤ (X : ℝ) →
      E.FloorBound h.headBound [] x :=
  Classical.choose_spec (h.compact (h.tail.start : ℝ)⁻¹
    (inv_pos.mpr (Rat.cast_pos.mpr h.tail.start_pos)))

noncomputable def GExpr.WFAE.compiledDensity {E : GExpr} {X : ℚ} (h : E.WFAE X) (x : ℝ) : ℝ :=
  guardedAffineDensity .reciprocal
    (guardedAffineEmit (1 / X) h.tail.start (E.compileReciprocal h.headBound)) x +
  guardedTailPhysicalDensity h.tail.start h.tail.period
    (guardedTailEmit h.tail.start h.tail.period h.tail.terms) x

/-- The generic head compiler combines with a supplied almost-everywhere tail. -/
theorem gexpr_compile_ae_tail (E : GExpr) {X : ℚ} (h : E.WFAE X) :
    E.cont =ᵐ[volume.restrict (Ioo 0 (X : ℝ))] h.compiledDensity := by
  classical
  have hLo : (0 : ℚ) < 1 / X := one_div_pos.mpr h.window_pos
  have hU : (0 : ℝ) < h.tail.start := Rat.cast_pos.mpr h.tail.start_pos
  have he := emittedDensity_reciprocal_ae (E.compileReciprocal h.headBound)
    (1 / X) h.tail.start hLo
  have ht := (ae_restrict_iff' measurableSet_Ioo).mp h.tail.agrees
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [he, ht, volume.ae_ne (h.tail.start : ℝ)⁻¹] with x he ht hxne hxwin
  have hx : 0 < x := hxwin.1
  by_cases hh : (h.tail.start : ℝ)⁻¹ < x
  · have hw : x⁻¹ ∈ Ioo ((1 / X : ℚ) : ℝ) (h.tail.start : ℝ) := by
      apply (reciprocal_window_iff (1 / X) h.tail.start x hLo h.tail.start_pos hx).mp
      simpa only [Set.mem_Ioo, Rat.cast_inv, Rat.cast_div, Rat.cast_one, one_div, inv_inv] using
        (show (h.tail.start : ℝ)⁻¹ < x ∧ x < (X : ℝ) from ⟨hh, hxwin.2⟩)
    have hhead : guardedAffineDensity .reciprocal
        (guardedAffineEmit (1 / X) h.tail.start (E.compileReciprocal h.headBound)) x = E.cont x := by
      rw [he hx, if_pos hw]
      exact E.compileReciprocal_value h.headBound x hx (h.headBound_spec x hh.le hxwin.2.le)
    have htmem : x ∉ Ioo 0 (h.tail.start : ℝ)⁻¹ :=
      fun hm => (not_lt_of_ge hh.le) hm.2
    simp only [GExpr.WFAE.compiledDensity, hhead, guardedTailPhysicalDensity,
      indicator_of_notMem htmem, add_zero]
  · have hle : x ≤ (h.tail.start : ℝ)⁻¹ := le_of_not_gt hh
    have hlt : x < (h.tail.start : ℝ)⁻¹ := lt_of_le_of_ne hle hxne
    have hu : (h.tail.start : ℝ) ≤ x⁻¹ := (le_inv_comm₀ hU hx).mpr hle
    have hw : x⁻¹ ∉ Ioo ((1 / X : ℚ) : ℝ) (h.tail.start : ℝ) :=
      fun hm => (not_lt_of_ge hu) hm.2
    have hhead : guardedAffineDensity .reciprocal
        (guardedAffineEmit (1 / X) h.tail.start (E.compileReciprocal h.headBound)) x = 0 := by
      rw [he hx, if_neg hw]
    simpa only [GExpr.WFAE.compiledDensity, hhead, zero_add] using ht ⟨hx, hlt⟩

end CatalanCore.Uniform.Content.Generic.UR
