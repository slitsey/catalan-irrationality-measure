module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityIndexControl
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityBudget

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity

namespace GuardedDensity

theorem choose_trace_aligned (g : Guard) (a c : GExpr) (env : List ℤ) (n p : ℕ) (x : ℝ)
    (ha : a.TraceAligned env n p x) (hc : c.TraceAligned env n p x)
    (hg : (g.disc env n p ↔ g.cont env x) ∨ a.contAt env x = c.contAt env x) :
    (GExpr.choose g a c).TraceAligned env n p x := by
  classical
  constructor
  · by_cases hd : g.disc env n p
    · simpa only [if_pos hd] using ha
    · simpa only [if_neg hd] using hc
  · rcases hg with hg | hv
    · by_cases hd : g.disc env n p
      · have hcont := hg.mp hd
        simp only [if_pos hd, if_pos hcont]
      · have hcont : ¬g.cont env x := fun h => hd (hg.mpr h)
        simp only [if_neg hd, if_neg hcont]
    · simp only [hv, ite_self]

end GuardedDensity

/-- Stable-zero WF sites imply trace alignment off finitely many explicit compact guard tubes. -/
theorem GExpr.trace_control (E : GExpr) (env : List ℤ) (b : ℝ) (X : ℚ) (hb : 0 < b)
    (htie : E.ZeroTies X env) :
    TubeControl (fun n p => 0 < n → 0 < p → b ≤ (p : ℝ) / n → (p : ℝ) / n ≤ (X : ℝ) →
      E.TraceAligned env n p ((p : ℝ) / n)) := by
  classical
  revert htie
  induction E generalizing env with
  | affine a c offset => intro _; exact TubeControl.of_forall (by intros; trivial)
  | integer a => intro htie; exact a.control env b (X : ℝ) hb htie
  | add a c iha ihc =>
      rintro ⟨ha, hc⟩
      apply ((iha env ha).and (ihc env hc)).imp
      intro n p h hn hp hbx hxX
      exact ⟨h.1 hn hp hbx hxX, h.2 hn hp hbx hxX⟩
  | scale c a ih => intro htie; exact ih env htie
  | indexScale c a ih => intro htie; exact ih env htie
  | choose g a c iha ihc =>
      rintro ⟨hg, ha, hc⟩
      have hbody := (iha env ha).and (ihc env hc)
      rcases hg with hg | hv
      · apply (hbody.and (g.control env b (X : ℝ) hb hg)).imp
        intro n p h hn hp hbx hxX
        exact choose_trace_aligned g a c env n p ((p : ℝ) / n)
          (h.1.1 hn hp hbx hxX) (h.1.2 hn hp hbx hxX) (Or.inl (h.2 hn hp hbx hxX))
      · apply hbody.imp
        intro n p h hn hp hbx hxX
        exact choose_trace_aligned g a c env n p ((p : ℝ) / n)
          (h.1 hn hp hbx hxX) (h.2 hn hp hbx hxX)
          (Or.inr (hv ((p : ℝ) / n) (hb.trans_le hbx) hxX))
  | min a c iha ihc =>
      rintro ⟨ha, hc⟩
      apply ((iha env ha).and (ihc env hc)).imp
      intro n p h hn hp hbx hxX
      exact ⟨h.1 hn hp hbx hxX, h.2 hn hp hbx hxX⟩
  | max a c iha ihc =>
      rintro ⟨ha, hc⟩
      apply ((iha env ha).and (ihc env hc)).imp
      intro n p h hn hp hbx hxX
      exact ⟨h.1 hn hp hbx hxX, h.2 hn hp hbx hxX⟩
  | sum lo hi body ih =>
      rintro ⟨hlo, hhi, hbody⟩
      obtain ⟨K, hK⟩ := IExpr.interval_bound lo hi env b (X : ℝ) hb
      let is := GExpr.indices (-(K : ℤ)) K
      let reach : ℤ → Prop := fun i => ∃ x : ℝ, 0 < x ∧ x ≤ (X : ℝ) ∧
        i ∈ GExpr.indices (lo.cont env x) (hi.cont env x)
      have hbc : TubeControl (fun n p => ∀ i ∈ is, reach i →
          0 < n → 0 < p → b ≤ (p : ℝ) / n → (p : ℝ) / n ≤ (X : ℝ) →
            body.TraceAligned (i :: env) n p ((p : ℝ) / n)) := by
        apply TubeControl.all_list
        intro i _
        by_cases hr : reach i
        · apply (ih (i :: env) (hbody i hr)).imp
          intro n p h _
          exact h
        · exact TubeControl.of_forall (fun n p h => False.elim (hr h))
      have hec := (lo.control env b (X : ℝ) hb hlo).and (hi.control env b (X : ℝ) hb hhi)
      apply (hec.and hbc).imp
      intro n p h hn hp hbx hxX
      refine ⟨h.1.1 hn hp hbx hxX, h.1.2 hn hp hbx hxX, ?_⟩
      intro i hi'
      obtain ⟨hlo', hhi'⟩ := hK ((p : ℝ) / n) hbx hxX
      have hib := (mem_indices_iff _ _ _).mp hi'
      have hie : i ∈ is := (mem_indices_iff _ _ _).mpr ⟨by omega, by omega⟩
      have hir : reach i := ⟨(p : ℝ) / n, hb.trans_le hbx, hxX, hi'⟩
      exact h.2 i hie hir hn hp hbx hxX
  | labels order body ih =>
      intro htie
      have hc : TubeControl (fun n p => ∀ i ∈ order, 0 < n → 0 < p →
          b ≤ (p : ℝ) / n → (p : ℝ) / n ≤ (X : ℝ) →
            body.TraceAligned (i :: env) n p ((p : ℝ) / n)) :=
        TubeControl.all_list order _ (fun i hi => ih (i :: env) (htie i hi))
      apply hc.imp
      intro n p h hn hp hbx hxX i hi
      exact h i hi hn hp hbx hxX
  | residue a =>
      intro htie
      simpa only [GExpr.TraceAligned, ReciprocalAffine.disc, ReciprocalAffine.cont] using
        a.toAffine.floor_control env b (X : ℝ) hb htie

#print axioms GExpr.trace_control

end CatalanCore.Uniform.Content.Generic.UR
