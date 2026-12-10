module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.RowBands
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.HardSeed

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_saturated {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∀ x ∈ e.interval 2, (y 1 x).re < (y 0 x).re := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hseed : ∃ x ∈ e.interval 2, (y 1 x).re < (y 0 x).re := by
    apply inverse_half_meeting_gap_seed hu hcb he.end_neg_one.1 he.end_neg_one.2.1
    intro x hx
    have hxI : x ∈ e.interval 1 := hx
    have hx0 : x ≠ 0 := by intro heq; subst x; linarith [hx.2]
    refine ⟨quartic_row_band h hy he x (Or.inl hxI),?_⟩
    simpa [Ends.sheet,Equiv.swap_apply_def] using (hy.y_real 1 x hxI hx0 0).2
  have hx0 (x : ℝ) (hx : x ∈ e.interval 2) : x ≠ 0 := by
    have hh : x < e.cb := hx.2
    intro heq; subst x; linarith
  have hne (x : ℝ) (hx : x ∈ e.interval 2) : y 0 x ≠ y 1 x := by
    have hh : x < e.cb := hx.2
    exact SheetFields.interval_ne h hy 2 hx (hx0 x hx)
      (by intro heq; subst x; linarith [h.ca_between.1]) (by decide)
  obtain ⟨q,hq,hqpos⟩ := hseed
  exact hy.positive_trace_gap 2 (by simpa [Ends.interval] using (isPreconnected_Ioo : IsPreconnected (Ioo (-1) e.cb)))
    (fun x hx => hx) hx0 1 0 (by simp [Ends.sheet]) (by simp [Ends.sheet]) hne hq hqpos

#print axioms quartic_saturated
end CatalanCore.Uniform.Root.G239.Curve
