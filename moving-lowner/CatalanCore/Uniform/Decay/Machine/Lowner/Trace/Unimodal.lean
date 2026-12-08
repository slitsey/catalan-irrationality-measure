module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Monotone
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Set Filter Topology

 theorem strictMonoOn_Iic_of_deriv_pos_off_finset {f : ℝ → ℝ} (hf : Continuous f)
    (F : Finset ℝ) (s : ℝ) (hd : ∀ x < s, x ∉ F → 0 < deriv f x) :
    StrictMonoOn f (Iic s) := by
  intro a ha b hb hab
  exact lt_of_deriv_pos_off_finset hf F hab (fun x hx hF => hd x (lt_of_lt_of_le hx.2 hb) hF)

 theorem strictAntiOn_Ici_of_deriv_neg_off_finset {f : ℝ → ℝ} (hf : Continuous f)
    (F : Finset ℝ) (s : ℝ) (hd : ∀ x, s < x → x ∉ F → deriv f x < 0) :
    StrictAntiOn f (Ici s) := by
  intro a ha b hb hab
  have hh : -f a < -f b := lt_of_deriv_pos_off_finset hf.neg F hab (fun x hx hF => by
    have hn := hd x (lt_of_le_of_lt ha hx.1) hF
    have hxder := differentiableAt_of_deriv_ne_zero hn.ne
    rw [hxder.hasDerivAt.neg.deriv]
    exact neg_pos.mpr hn)
  linarith

/-- The opposite limits and a zero before the unique maximum determine every
real sign, including strict positivity of the limiting constant. -/
 theorem real_signs_of_monotone_limits {f : ℝ → ℝ} {s j L : ℝ} (hj : j < s)
    (hinc : StrictMonoOn f (Iic s)) (hdec : StrictAntiOn f (Ici s))
    (hbot : Tendsto f atBot (𝓝 (-L))) (htop : Tendsto f atTop (𝓝 L)) (hzero : f j = 0) :
    0 < L ∧ (∀ t < j, f t < 0) ∧ (∀ t, j < t → 0 < f t) ∧ (∀ t, f t ≤ f s) := by
  have hneg : ∀ t < j, f t < 0 := by
    intro t ht
    simpa only [hzero] using hinc (le_of_lt (ht.trans hj)) hj.le ht
  have ha : j-1 < j := by linarith
  have hL : -L ≤ f (j-1) := le_of_tendsto hbot (eventually_atBot.mpr ⟨j-1,fun x hx =>
    hinc.monotoneOn (show x ≤ s by linarith) (show j-1 ≤ s by linarith) hx⟩)
  have hposL : 0 < L := by linarith [hneg (j-1) ha]
  refine ⟨hposL,hneg,?_,?_⟩
  · intro t ht
    by_cases hts : t ≤ s
    · simpa only [hzero] using hinc hj.le hts ht
    · have hst : s ≤ t := le_of_lt (lt_of_not_ge hts)
      have hlim : L ≤ f t := le_of_tendsto htop (eventually_atTop.mpr ⟨t,fun x hx =>
        hdec.antitoneOn hst (hst.trans hx) hx⟩)
      exact hposL.trans_le hlim
  · intro t
    rcases le_total t s with ht|ht
    · exact hinc.monotoneOn ht le_rfl ht
    · exact hdec.antitoneOn le_rfl ht ht

#print axioms real_signs_of_monotone_limits
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

