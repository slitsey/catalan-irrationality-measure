module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Hard

private theorem root_product_bound (s : Multiset ℂ) (d : ℂ)
    (h : ∀ a ∈ s, ‖d‖ ≤ ‖a‖) :
    ‖(s.map (d - ·)).prod‖ ≤ (2 : ℝ) ^ s.card * ‖(s.map (0 - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ‖d - a‖ ≤ 2 * ‖a‖ := by
      calc
        ‖d - a‖ ≤ ‖d‖ + ‖a‖ := norm_sub_le _ _
        _ ≤ 2 * ‖a‖ := by linarith [h a (by simp)]
    have hs := ih (fun b hb => h b (by simp [hb]))
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons,
      pow_succ, zero_sub, norm_neg]
    calc
      ‖d - a‖ * ‖(s.map (d - ·)).prod‖ ≤
          (2 * ‖a‖) * ((2 : ℝ) ^ s.card * ‖(s.map (0 - ·)).prod‖) :=
        mul_le_mul ha hs (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- A zero-free polynomial on a disc costs at most two per root. -/
theorem disc_bound (p : Polynomial ℂ) (R : ℝ) (d : ℂ)
    (hz : ∀ z : ℂ, ‖z‖ ≤ R → p.eval z ≠ 0) (hd : ‖d‖ ≤ R) :
    ‖p.eval d‖ ≤ (2 : ℝ) ^ p.natDegree * ‖p.eval 0‖ := by
  have hp : p ≠ 0 := by
    intro hp
    have := hz d hd
    simp [hp] at this
  have hr : ∀ a ∈ p.roots, ‖d‖ ≤ ‖a‖ := by
    intro a ha
    have ha0 := (Polynomial.mem_roots hp).mp ha
    have hra : R < ‖a‖ := by
      by_contra hh
      exact hz a (le_of_not_gt hh) ha0
    exact hd.trans hra.le
  have hf := IsAlgClosed.splits p
  rw [hf.eval_eq_prod_roots d, hf.eval_eq_prod_roots 0, norm_mul, norm_mul]
  calc
    ‖p.leadingCoeff‖ * ‖(p.roots.map (d - ·)).prod‖ ≤
        ‖p.leadingCoeff‖ * ((2 : ℝ) ^ p.roots.card * ‖(p.roots.map (0 - ·)).prod‖) :=
      mul_le_mul_of_nonneg_left (root_product_bound p.roots d hr) (norm_nonneg _)
    _ = _ := by rw [← hf.natDegree_eq_card_roots]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Hard
