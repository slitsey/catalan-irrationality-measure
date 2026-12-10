module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.GapSigns
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.MeetingRight

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_col_band_off_node {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x ∈ e.interval 4, x ≠ d.ca → 0 < (y 3 x).im := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hleft : ∃ x ∈ Ioo e.s₁ d.ca, 0 < (y 3 x).im := by
    apply half_meeting_seed_from_left hs0 h.ca_between.1 he.end_s₁.1
    · intro x hx
      have hx0 : x ≠ 0 := ne_of_gt hx.1
      have hxI : x ∈ e.interval 3 := ⟨by linarith [hx.1],hx.2⟩
      constructor
      · simpa only [Complex.sub_re] using sub_pos.mpr (quartic_col_left h hy x hx)
      · simp only [Complex.sub_im,hy.trace_im_eq_zero 3 hxI hx0 2 (by norm_num [Ends.sheet,Equiv.swap_apply_def]),
          hy.trace_im_eq_zero 3 hxI hx0 3 (by norm_num [Ends.sheet,Equiv.swap_apply_def]),sub_self]
    · intro x hx
      have hxI : x ∈ e.interval 4 := ⟨hx.1,by linarith [hx.2,h.ca_between.2]⟩
      have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1] : 0<x)
      simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 4 x hxI hx0 2).2
  have hright : ∃ x ∈ Ioo d.ca e.s₂, 0 < (y 3 x).im := by
    apply half_meeting_seed_from_right h.ca_between.2 hs1 he.end_s₂.1
    · intro x hx
      have hxI : x ∈ e.interval 5 := hx
      have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1] : 0<x)
      constructor
      · simpa only [Complex.sub_re] using sub_neg.mpr (quartic_col_right h hy x hxI)
      · simp only [Complex.sub_im,hy.trace_im_eq_zero 5 hxI hx0 2 (by norm_num [Ends.sheet,Equiv.swap_apply_def]),
          hy.trace_im_eq_zero 5 hxI hx0 3 (by norm_num [Ends.sheet,Equiv.swap_apply_def]),sub_self]
    · intro x hx
      have hxI : x ∈ e.interval 4 := ⟨by linarith [hx.1,h.ca_between.1],hx.2⟩
      have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1,h.ca_between.1] : 0<x)
      simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 4 x hxI hx0 2).2
  have hpos {J : Set ℝ} (hJ : IsPreconnected J) (hJI : J ⊆ e.interval 4)
      (hJn : ∀ x ∈ J, x ≠ d.ca) (hseed : ∃ x ∈ J, 0 < (y 3 x).im) :
      ∀ x ∈ J, 0 < (y 3 x).im := by
    have hx0 (x : ℝ) (hx : x ∈ J) : x ≠ 0 := ne_of_gt (by
      have hh : e.s₁ < x := (hJI hx).1
      linarith)
    have hne (x : ℝ) (hx : x ∈ J) : y 3 x ≠ y (Ends.sheet 4 3) x := by
      apply SheetFields.interval_ne h hy 4 (hJI hx) (hx0 x hx) (hJn x hx)
      norm_num [Ends.sheet,Equiv.swap_apply_def]
    obtain ⟨q,hq,hqpos⟩ := hseed
    exact hy.positive_trace_im 4 hJ hJI hx0 3 hne hq hqpos
  have hL := hpos isPreconnected_Ioo
    (fun x (hx : x ∈ Ioo e.s₁ d.ca) => show x ∈ e.interval 4 from ⟨hx.1,by linarith [hx.2,h.ca_between.2]⟩)
    (fun x hx => hx.2.ne) hleft
  have hR := hpos isPreconnected_Ioo
    (fun x (hx : x ∈ Ioo d.ca e.s₂) => show x ∈ e.interval 4 from ⟨by linarith [hx.1,h.ca_between.1],hx.2⟩)
    (fun x hx => hx.1.ne') hright
  intro x hx hxca
  rcases lt_or_gt_of_ne hxca with hl | hr
  · exact hL x ⟨hx.1,hl⟩
  · exact hR x ⟨hr,hx.2⟩

 theorem quartic_col_band_nonnegative {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x ∈ e.interval 4, 0 ≤ (y 3 x).im := by
  intro x hx
  by_cases hxca : x=d.ca
  · subst x
    have hca0 : d.ca ≠ 0 := by
      have hs0 := e.order.2.2.2.1
      intro heq; linarith [h.ca_between.1]
    haveI := right_nhdsWithin_Ioo_neBot h.ca_between.1
    have hc := Complex.continuous_im.continuousAt.comp (hy.trace_continuousAt 4 hx hca0 3)
    apply ge_of_tendsto (hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[Ioo e.s₁ d.ca] d.ca ≤ 𝓝 d.ca))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (quartic_col_band_off_node h hy he t ⟨ht.1,lt_trans ht.2 h.ca_between.2⟩ ht.2.ne).le
  · exact (quartic_col_band_off_node h hy he x hx hxca).le

#print axioms quartic_col_band_off_node
#print axioms quartic_col_band_nonnegative
end CatalanCore.Uniform.Root.G239.Curve
