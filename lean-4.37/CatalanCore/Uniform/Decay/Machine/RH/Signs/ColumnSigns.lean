module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Column

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology
open CatalanMeasure.Parametric

namespace Curve
variable {P : Parameters} (C : Curve P)

/-- The column band and its two endpoints have zero phase. -/
theorem colPhase_eq_zero_on_band : ∀ x ∈ Icc C.s₁ C.s₂, C.colPhase x = 0 := by
  have ho := C.order
  have hcont : ContinuousOn C.colPhase (Icc C.s₁ C.s₂) := by
    intro x hx
    exact (C.continuousAt_colPhase ⟨lt_of_lt_of_le ho.2.2.2.1 hx.1,
      lt_of_le_of_lt hx.2 ho.2.2.2.2.2.1⟩).continuousWithinAt
  have hd : ∀ x ∈ interior (Icc C.s₁ C.s₂), deriv C.colPhase x = 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hxi : x ∈ C.interval 4 := by simpa [Ends.interval] using hx
    have hx0 : 0 < x := lt_trans ho.2.2.2.1 hx.1
    have hx1 : x < 1 := lt_trans hx.2 ho.2.2.2.2.2.1
    have he := congrArg Complex.re (C.y_real 4 x hxi (ne_of_gt hx0) 2).2
    have hyr : (C.y 2 x).re = (C.y 3 x).re := by
      simpa [Ends.sheet, Equiv.swap_apply_def] using he
    rw [(C.hasDerivAt_colPhase hxi hx0 hx1).deriv, hyr, sub_self]
  have hdiff : DifferentiableOn ℝ C.colPhase (interior (Icc C.s₁ C.s₂)) := by
    intro x hx
    rw [interior_Icc] at hx
    have hxi : x ∈ C.interval 4 := by simpa [Ends.interval] using hx
    exact (C.hasDerivAt_colPhase hxi (lt_trans ho.2.2.2.1 hx.1)
      (lt_trans hx.2 ho.2.2.2.2.2.1)).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc C.s₁ C.s₂) hcont hdiff
    (fun x hx => le_of_eq (hd x hx).symm)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc C.s₁ C.s₂) hcont hdiff
    (fun x hx => le_of_eq (hd x hx))
  have hs : C.s₁ ≤ C.s₂ := le_of_lt ho.2.2.2.2.1
  have hstart : C.colPhase C.s₁ = 0 := C.g_col
  intro x hx
  have heq := le_antisymm (ha ⟨le_rfl, hs⟩ hx hx.1) (hm ⟨le_rfl, hs⟩ hx hx.1)
  exact heq.trans hstart

/-- The column phase is negative on both open gaps. -/
theorem colPhase_neg_on_gaps :
    ∀ x ∈ Ioo 0 C.s₁ ∪ C.interval 5, C.colPhase x < 0 := by
  have ho := C.order
  intro x hx
  rcases hx with hx | hx
  · have hc : ContinuousOn C.colPhase (Icc x C.s₁) := by
      intro t ht
      exact (C.continuousAt_colPhase ⟨lt_of_lt_of_le hx.1 ht.1,
        lt_of_le_of_lt ht.2 (lt_trans ho.2.2.2.2.1 ho.2.2.2.2.2.1)⟩).continuousWithinAt
    have hm := strictMonoOn_of_deriv_pos (convex_Icc x C.s₁) hc (by
      intro t ht
      rw [interior_Icc] at ht
      have ht0 := lt_trans hx.1 ht.1
      have hti : t ∈ C.interval 3 := by
        simp only [Ends.interval, Matrix.cons_val_succ, Matrix.cons_val_zero]
        exact ⟨lt_trans ho.2.2.1 ht0, ht.2⟩
      rw [(C.hasDerivAt_colPhase hti ht0
        (lt_trans ht.2 (lt_trans ho.2.2.2.2.1 ho.2.2.2.2.2.1))).deriv]
      exact sub_pos.mpr (C.col_left t ⟨ht0, ht.2⟩))
    simpa only [C.colPhase_eq_zero_on_band C.s₁ ⟨le_rfl, le_of_lt ho.2.2.2.2.1⟩]
      using hm ⟨le_rfl, le_of_lt hx.2⟩ ⟨le_of_lt hx.2, le_rfl⟩ hx.2
  · have hxx : x ∈ Ioo C.s₂ 1 := by simpa [Ends.interval] using hx
    have hc : ContinuousOn C.colPhase (Icc C.s₂ x) := by
      intro t ht
      exact (C.continuousAt_colPhase ⟨lt_of_lt_of_le
        (lt_trans ho.2.2.2.1 ho.2.2.2.2.1) ht.1, lt_of_le_of_lt ht.2 hxx.2⟩).continuousWithinAt
    have hm := strictAntiOn_of_deriv_neg (convex_Icc C.s₂ x) hc (by
      intro t ht
      rw [interior_Icc] at ht
      have ht0 := lt_trans (lt_trans ho.2.2.2.1 ho.2.2.2.2.1) ht.1
      have ht1 := lt_trans ht.2 hxx.2
      have hti : t ∈ C.interval 5 := by simpa [Ends.interval] using And.intro ht.1 ht1
      rw [(C.hasDerivAt_colPhase hti ht0 ht1).deriv]
      exact sub_neg.mpr (C.col_right t hti))
    simpa only [C.colPhase_eq_zero_on_band C.s₂ ⟨le_of_lt ho.2.2.2.2.1, le_rfl⟩]
      using hm ⟨le_rfl, le_of_lt hxx.1⟩ ⟨le_of_lt hxx.1, le_rfl⟩ hxx.1

end Curve
end CatalanCore.Uniform.Decay.Machine.RH

