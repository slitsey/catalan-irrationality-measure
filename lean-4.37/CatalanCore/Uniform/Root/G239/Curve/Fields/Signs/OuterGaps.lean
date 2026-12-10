module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Intervals
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Propagation

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem SheetFields.outer_gap_seeds {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    (∃ x ∈ e.interval 0, (y 2 x).re < (y 0 x).re) ∧
    (∃ x ∈ e.interval 8, (y 0 x).re < (y 2 x).re) := by
  have ha : 0 < AlgebraicData.a1 P := (AlgebraicData.marking_inequalities h.admissible).1
  let H : ℂ → ℂ := fun z => z*y 0 z-z*y 2 z
  have ht : Tendsto H (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (-(AlgebraicData.a1 P : ℂ))) := by
    simpa [H] using (hy.mark_infty 0).sub (hy.mark_infty 2)
  have hcont (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) :
      ContinuousWithinAt H {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    (continuousWithinAt_id.mul (hy.upper_continuousWithinAt I hx hx0 0)).sub
      (continuousWithinAt_id.mul (hy.upper_continuousWithinAt I hx hx0 2))
  have hc : ∀ x ∈ e.interval 0 ∪ e.interval 8,
      ContinuousWithinAt H {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
    intro x hx
    rcases hx with hx | hx
    · have hxl : x < e.uL := hx
      exact hcont 0 hx (by intro he; subst x; linarith [e.order.1])
    · have hxr : e.m₂ < x := hx
      have hm1 := e.order.2.2.2.2.2.2.1
      have hm := e.order.2.2.2.2.2.2.2
      exact hcont 8 hx (by intro he; subst x; linarith)
  obtain ⟨R,hR⟩ := real_bound_of_upperInfinity hc ht (half_pos ha)
  have hmul (x : ℝ) (hx : x ∈ e.interval 0 ∪ e.interval 8) (hn : R < ‖(x : ℂ)‖) :
      x*((y 0 x).re-(y 2 x).re) < 0 := by
    have hb := hR x hx hn
    have he := Complex.re_le_norm (H (x : ℂ) - (-(AlgebraicData.a1 P : ℂ)))
    have heq : (H (x : ℂ) - (-(AlgebraicData.a1 P : ℂ))).re =
        x*((y 0 x).re-(y 2 x).re)+AlgebraicData.a1 P := by
      simp only [H,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,Complex.neg_re]
      ring
    rw [heq] at he
    linarith
  let xL : ℝ := -(|R|+|e.uL|+1)
  have hxLn : xL < 0 := by dsimp [xL]; linarith [abs_nonneg R,abs_nonneg e.uL]
  have hxL : xL ∈ e.interval 0 := by
    change xL < e.uL
    dsimp [xL]
    linarith [neg_abs_le e.uL,abs_nonneg R]
  have hxLR : R < ‖(xL : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg hxLn]
    dsimp [xL]
    linarith [le_abs_self R,abs_nonneg e.uL]
  let xR : ℝ := |R|+|e.m₂|+1
  have hxRp : 0 < xR := by dsimp [xR]; linarith [abs_nonneg R,abs_nonneg e.m₂]
  have hxR : xR ∈ e.interval 8 := by
    change e.m₂ < xR
    dsimp [xR]
    linarith [le_abs_self e.m₂,abs_nonneg R]
  have hxRR : R < ‖(xR : ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxRp]
    dsimp [xR]
    linarith [le_abs_self R,abs_nonneg e.m₂]
  constructor
  · refine ⟨xL,hxL,?_⟩
    rcases mul_neg_iff.mp (hmul xL (Or.inl hxL) hxLR) with hp | hp
    · linarith [hp.1]
    · exact sub_pos.mp hp.2
  · refine ⟨xR,hxR,?_⟩
    rcases mul_neg_iff.mp (hmul xR (Or.inr hxR) hxRR) with hp | hp
    · exact sub_neg.mp hp.2
    · linarith [hp.1]

theorem quartic_gap_left {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    ∀ x ∈ e.interval 0, (y 2 x).re < (y 0 x).re := by
  obtain ⟨q,hq,hpos⟩ := (hy.outer_gap_seeds h).1
  have hx0 (x : ℝ) (hx : x ∈ e.interval 0) : x ≠ 0 := by
    have hh : x < e.uL := hx
    intro he
    subst x
    linarith [e.order.1]
  have hne (x : ℝ) (hx : x ∈ e.interval 0) : y 0 x ≠ y 2 x := by
    have hxl : x < e.uL := hx
    have hca := h.ca_between.1
    have hs0 := e.order.2.2.2.1
    exact SheetFields.interval_ne h hy 0 hx (hx0 x hx) (by intro he; subst x; linarith [e.order.1]) (by decide)
  exact hy.positive_trace_gap 0 (by simpa [Ends.interval] using (isPreconnected_Iio : IsPreconnected (Iio e.uL)))
    (fun x hx => hx) hx0 2 0 (by simp [Ends.sheet]) (by simp [Ends.sheet]) hne hq hpos

theorem quartic_gap_right {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y) :
    ∀ x ∈ e.interval 8, (y 0 x).re < (y 2 x).re := by
  obtain ⟨q,hq,hpos⟩ := (hy.outer_gap_seeds h).2
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  have hx0 (x : ℝ) (hx : x ∈ e.interval 8) : x ≠ 0 := by
    have hh : e.m₂ < x := hx
    intro he
    subst x
    linarith
  have hne (x : ℝ) (hx : x ∈ e.interval 8) : y 2 x ≠ y 0 x := by
    have hxr : e.m₂ < x := hx
    have hca := h.ca_between.2
    exact SheetFields.interval_ne h hy 8 hx (hx0 x hx) (by intro he; subst x; linarith) (by decide)
  exact hy.positive_trace_gap 8 (by simpa [Ends.interval] using (isPreconnected_Ioi : IsPreconnected (Ioi e.m₂)))
    (fun x hx => hx) hx0 0 2 (by simp [Ends.sheet]) (by simp [Ends.sheet]) hne hq hpos

#print axioms quartic_gap_left
#print axioms quartic_gap_right
end CatalanCore.Uniform.Root.G239.Curve
