module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.PoleGaps
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.OuterGaps

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_col_left {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    ∀ x ∈ Ioo 0 e.s₁, (y 3 x).re < (y 2 x).re := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  obtain ⟨q,hq,hpos⟩ := (quartic_pole_gap_seeds h hy).1
  have hJI : Ioo 0 e.s₁ ⊆ e.interval 3 := fun x hx => ⟨by linarith [hx.1],hx.2⟩
  have hx0 : ∀ x ∈ Ioo 0 e.s₁, x ≠ 0 := fun x hx => ne_of_gt hx.1
  have hne (x : ℝ) (hx : x ∈ Ioo 0 e.s₁) : y 2 x ≠ y 3 x := by
    exact SheetFields.interval_ne h hy 3 (hJI hx) (hx0 x hx)
      (by intro he; subst x; linarith [h.ca_between.1,hx.2]) (by decide)
  exact hy.positive_trace_gap 3 isPreconnected_Ioo hJI hx0 3 2
    (by norm_num [Ends.sheet,Equiv.swap_apply_def]) (by norm_num [Ends.sheet,Equiv.swap_apply_def]) hne hq hpos

 theorem quartic_col_right {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    ∀ x ∈ e.interval 5, (y 2 x).re < (y 3 x).re := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  obtain ⟨q,hq,hpos⟩ := (quartic_pole_gap_seeds h hy).2.1
  have hx0 (x : ℝ) (hx : x ∈ e.interval 5) : x ≠ 0 := by
    have hh : e.s₂ < x := hx.1
    intro he; subst x; linarith
  have hne (x : ℝ) (hx : x ∈ e.interval 5) : y 3 x ≠ y 2 x := by
    have hh : e.s₂ < x := hx.1
    exact SheetFields.interval_ne h hy 5 hx (hx0 x hx)
      (by intro he; subst x; linarith [h.ca_between.2]) (by decide)
  exact hy.positive_trace_gap 5 (by simpa [Ends.interval] using (isPreconnected_Ioo : IsPreconnected (Ioo e.s₂ 1)))
    (fun x hx => hx) hx0 2 3 (by norm_num [Ends.sheet,Equiv.swap_apply_def]) (by norm_num [Ends.sheet,Equiv.swap_apply_def]) hne hq hpos

 theorem quartic_gap_one {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    ∀ x ∈ e.interval 6, (y 2 x).re < (y 0 x).re := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  obtain ⟨q,hq,hpos⟩ := (quartic_pole_gap_seeds h hy).2.2
  have hx0 (x : ℝ) (hx : x ∈ e.interval 6) : x ≠ 0 := by
    have hh : 1 < x := hx.1
    intro he; subst x; linarith
  have hne (x : ℝ) (hx : x ∈ e.interval 6) : y 0 x ≠ y 2 x := by
    have hh : 1 < x := hx.1
    exact SheetFields.interval_ne h hy 6 hx (hx0 x hx)
      (by intro he; subst x; linarith [h.ca_between.2]) (by decide)
  exact hy.positive_trace_gap 6 (by simpa [Ends.interval] using (isPreconnected_Ioo : IsPreconnected (Ioo 1 e.m₁)))
    (fun x hx => hx) hx0 2 0 (by norm_num [Ends.sheet,Equiv.swap_apply_def]) (by norm_num [Ends.sheet,Equiv.swap_apply_def]) hne hq hpos

#print axioms quartic_col_left
#print axioms quartic_col_right
#print axioms quartic_gap_one
end CatalanCore.Uniform.Root.G239.Curve
