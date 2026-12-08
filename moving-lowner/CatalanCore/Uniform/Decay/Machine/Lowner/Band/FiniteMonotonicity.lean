module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Set Filter Topology

/-- A continuous potential is monotone through finitely many charges, even when
the derivative is defined only away from them. -/
theorem le_of_hasDerivAt_nonneg_off_finset {f : ℝ → ℝ} (s : Finset ℝ)
    (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Ioo a b, x ∉ s → ∃ v, 0 ≤ v ∧ HasDerivAt f v x) :
    f a ≤ f b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf.continuousOn
      (show DifferentiableOn ℝ f (interior (Icc a b)) from by
        intro x hx
        obtain ⟨v,hv,hdv⟩ := hd x (by simpa only [interior_Icc] using hx) (by simp)
        exact hdv.differentiableAt.differentiableWithinAt)
      (by
        intro x hx
        obtain ⟨v,hv,hdv⟩ := hd x (by simpa only [interior_Icc] using hx) (by simp)
        simpa only [hdv.deriv] using hv)
    exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert p s hp ih =>
    by_cases hpa : a < p
    · by_cases hpb : p < b
      · have hl : f a ≤ f p := ih hpa.le (by
          intro x hx hxs
          apply hd x ⟨hx.1,hx.2.trans hpb⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_lt hx.2,hxs⟩)
        have hr : f p ≤ f b := ih hpb.le (by
          intro x hx hxs
          apply hd x ⟨hpa.trans hx.1,hx.2⟩
          simp only [Finset.mem_insert,not_or]
          exact ⟨ne_of_gt hx.1,hxs⟩)
        exact hl.trans hr
      · apply ih hab
        intro x hx hxs
        apply hd x hx
        simp only [Finset.mem_insert,not_or]
        exact ⟨ne_of_lt (hx.2.trans_le (le_of_not_gt hpb)),hxs⟩
    · apply ih hab
      intro x hx hxs
      apply hd x hx
      simp only [Finset.mem_insert,not_or]
      exact ⟨ne_of_gt ((le_of_not_gt hpa).trans_lt hx.1),hxs⟩

theorem monotoneOn_of_hasDerivAt_nonneg_off_finset {f : ℝ → ℝ} (s : Finset ℝ)
    (hf : Continuous f) {D : Set ℝ} (hD : Convex ℝ D)
    (hd : ∀ x ∈ D, x ∉ s → ∃ v, 0 ≤ v ∧ HasDerivAt f v x) : MonotoneOn f D := by
  intro a ha b hb hab
  apply le_of_hasDerivAt_nonneg_off_finset s hf hab
  intro x hx hxs
  exact hd x (hD.ordConnected.out ha hb ⟨hx.1.le,hx.2.le⟩) hxs

#print axioms le_of_hasDerivAt_nonneg_off_finset
#print axioms monotoneOn_of_hasDerivAt_nonneg_off_finset

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
