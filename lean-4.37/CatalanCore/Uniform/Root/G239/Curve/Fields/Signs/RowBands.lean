module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.GapSigns
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.MeetingSeed

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_row_band {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x ∈ e.interval 1 ∪ e.interval 7, 0 < (y 2 x).im := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hleft : ∃ x ∈ e.interval 1, 0 < (y 2 x).im := by
    apply half_meeting_seed_from_left (a := e.uL-1) (by linarith) hu he.end_uL.1
    · intro x hx
      have hxI : x ∈ e.interval 0 := hx.2
      have hx0 : x ≠ 0 := by intro heq; subst x; linarith [hx.2]
      constructor
      · simpa only [Complex.sub_re] using sub_pos.mpr (quartic_gap_left h hy x hxI)
      · simp only [Complex.sub_im,hy.trace_im_eq_zero 0 hxI hx0 0 (by simp [Ends.sheet]),
          hy.trace_im_eq_zero 0 hxI hx0 2 (by simp [Ends.sheet]),sub_self]
    · intro x hx
      have hx0 : x ≠ 0 := by intro heq; subst x; linarith [hx.2]
      simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 1 x hx hx0 0).2
  have hright : ∃ x ∈ e.interval 7, 0 < (y 2 x).im := by
    apply half_meeting_seed_from_left hm1 hm he.end_m₁.1
    · intro x hx
      have hxI : x ∈ e.interval 6 := hx
      have hx0 : x ≠ 0 := by intro heq; subst x; linarith [hx.1]
      constructor
      · simpa only [Complex.sub_re] using sub_pos.mpr (quartic_gap_one h hy x hxI)
      · simp only [Complex.sub_im,hy.trace_im_eq_zero 6 hxI hx0 0 (by simp [Ends.sheet]),
          hy.trace_im_eq_zero 6 hxI hx0 2 (by simp [Ends.sheet]),sub_self]
    · intro x hx
      have hx0 : x ≠ 0 := by intro heq; subst x; linarith [hx.1]
      simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 7 x hx hx0 0).2
  have hband (I : Fin 9) (hI : I=1 ∨ I=7) (hseed : ∃ x ∈ e.interval I, 0 < (y 2 x).im) :
      ∀ x ∈ e.interval I, 0 < (y 2 x).im := by
    have hx0 (x : ℝ) (hx : x ∈ e.interval I) : x ≠ 0 := by
      rcases hI with rfl | rfl
      · have hh : x < -1 := hx.2
        intro heq; subst x; linarith
      · have hh : e.m₁ < x := hx.1
        intro heq; subst x; linarith
    have hne (x : ℝ) (hx : x ∈ e.interval I) : y 2 x ≠ y (Ends.sheet I 2) x := by
      have hca : x ≠ d.ca := by
        rcases hI with rfl | rfl
        · have hh : x < -1 := hx.2
          intro heq; subst x; linarith [h.ca_between.1]
        · have hh : e.m₁ < x := hx.1
          intro heq; subst x; linarith [h.ca_between.2]
      apply SheetFields.interval_ne h hy I hx (hx0 x hx) hca
      rcases hI with rfl | rfl <;> norm_num [Ends.sheet,Equiv.swap_apply_def]
    obtain ⟨q,hq,hpos⟩ := hseed
    apply hy.positive_trace_im I (J := e.interval I) ?_ (fun x hx => hx) hx0 2 hne hq hpos
    rcases hI with rfl | rfl <;> simpa [Ends.interval] using (isPreconnected_Ioo : IsPreconnected (Ioo _ _))
  intro x hx
  rcases hx with hx | hx
  · exact hband 1 (Or.inl rfl) hleft x hx
  · exact hband 7 (Or.inr rfl) hright x hx

#print axioms quartic_row_band
end CatalanCore.Uniform.Root.G239.Curve
