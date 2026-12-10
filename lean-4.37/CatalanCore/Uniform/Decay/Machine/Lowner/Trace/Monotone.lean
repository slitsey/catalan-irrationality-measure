module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Set

/-- Continuous primitives remain strictly increasing across finitely many
logarithmic charge singularities when their derivative is positive elsewhere. -/
theorem lt_of_deriv_pos_off_finset {f : ℝ → ℝ} (hf : Continuous f) (F : Finset ℝ)
    {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, x ∉ F → 0 < deriv f x) : f a < f b := by
  classical
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    have hm : StrictMonoOn f (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b)
      hf.continuousOn (fun x hx => hd x (by simpa using hx) (by simp))
    exact hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  | @insert c F hc ih =>
    by_cases hcab : c ∈ Ioo a b
    · have hac : f a < f c := ih hcab.1 fun x hx hxF =>
        hd x ⟨hx.1, hx.2.trans hcab.2⟩ (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_lt hx.2, hxF⟩)
      have hcb : f c < f b := ih hcab.2 fun x hx hxF =>
        hd x ⟨hcab.1.trans hx.1, hx.2⟩ (by simp only [Finset.mem_insert, not_or]; exact ⟨ne_of_gt hx.1, hxF⟩)
      exact hac.trans hcb
    · apply ih hab
      intro x hx hxF
      apply hd x hx
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun he => hcab (he ▸ hx), hxF⟩

theorem strictMonoOn_Iio_of_deriv_pos_off_finset {f : ℝ → ℝ} (hf : Continuous f)
    (F : Finset ℝ) (s : ℝ) (hd : ∀ x < s, x ∉ F → 0 < deriv f x) :
    StrictMonoOn f (Iio s) := by
  intro a ha b hb hab
  exact lt_of_deriv_pos_off_finset hf F hab (fun x hx hF => hd x (hx.2.trans hb) hF)

theorem strictAntiOn_Ioi_of_deriv_neg_off_finset {f : ℝ → ℝ} (hf : Continuous f)
    (F : Finset ℝ) (s : ℝ) (hd : ∀ x, s < x → x ∉ F → deriv f x < 0) :
    StrictAntiOn f (Ioi s) := by
  intro a ha b hb hab
  have hh : -f a < -f b := lt_of_deriv_pos_off_finset hf.neg F hab (fun x hx hF => by
    have hneg := hd x (ha.trans hx.1) hF
    have hxder : DifferentiableAt ℝ f x := differentiableAt_of_deriv_ne_zero hneg.ne
    rw [hxder.hasDerivAt.neg.deriv]
    exact neg_pos.mpr hneg)
  linarith

#print axioms lt_of_deriv_pos_off_finset

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
