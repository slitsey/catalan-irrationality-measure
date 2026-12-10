module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.FirstColumns

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix Filter Topology

theorem jump_first_two (p : Tuple) (t k : ℂ) (x : ℝ) (z : ℂ) (v : Fin 4 → ℂ) :
    ((v ᵥ* jump p t k x z) 0 = if x < -1 then v 0 else if x < 1 then v 1 else v 0) ∧
    ((v ᵥ* jump p t k x z) 1 = if x < -1 then v 1 else if x < 1 then v 0 else v 1) := by
  classical
  unfold jump
  split_ifs <;> simp_all [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;> linarith

theorem jump_first_sum (p : Tuple) (t k : ℂ) (x : ℝ) (z : ℂ) (v : Fin 4 → ℂ) :
    (v ᵥ* jump p t k x z) 0 + (v ᵥ* jump p t k x z) 1 = v 0 + v 1 := by
  rw [(jump_first_two p t k x z v).1, (jump_first_two p t k x z v).2]
  split_ifs <;> ring

theorem jump_first_difference (p : Tuple) (t k : ℂ) (x : ℝ) (z : ℂ) (v : Fin 4 → ℂ) :
    (v ᵥ* jump p t k x z) 0 - (v ᵥ* jump p t k x z) 1 =
      (if x < -1 then (1 : ℂ) else if x < 1 then -1 else 1) * (v 0 - v 1) := by
  rw [(jump_first_two p t k x z v).1, (jump_first_two p t k x z v).2]
  split_ifs <;> ring

theorem IsRow.first_sum_germ {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {x : ℝ} (hn : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → v z 0 + v z 1 = F z := by
  obtain ⟨G, hG, hj⟩ := hv.jump x hn h0 h1
  have hG₀ := (analyticAt_pi_iff.mp hG) 0
  have hG₁ := (analyticAt_pi_iff.mp hG) 1
  refine ⟨fun z => G z 0 + G z 1, hG₀.add hG₁, ?_⟩
  filter_upwards [hj] with z hz
  intro hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · have he := congrArg (fun u : Fin 4 → ℂ => u 0 + u 1) (hz.2 hi)
    rw [jump_first_sum] at he
    exact he
  · exact congrArg (fun u : Fin 4 → ℂ => u 0 + u 1) (hz.1 hi)

theorem real_square_sub_one_ne {x : ℝ} (hn : x ≠ -1) (h1 : x ≠ 1) :
    (x : ℂ) ^ 2 - 1 ≠ 0 := by
  have hh : x ^ 2 - 1 ≠ 0 := by
    intro heq
    have hp : (x - 1) * (x + 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hp with hp | hp
    · exact h1 (sub_eq_zero.mp hp)
    · exact hn (by linarith)
  exact_mod_cast hh

theorem square_root_continuation {x : ℝ} (hn : x ≠ -1) (h1 : x ≠ 1) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q (x : ℂ) ∧ q (x : ℂ) ≠ 0 ∧ ∀ z : ℂ,
      (0 < z.im → sq z = q z) ∧
      (z.im < 0 → sq z = (if x < -1 then (1 : ℂ) else if x < 1 then -1 else 1) * q z) := by
  have hne (q : ℂ) (hq : q ^ 2 = (x : ℂ) ^ 2 - 1) : q ≠ 0 := by
    intro he
    exact real_square_sub_one_ne hn h1 (by rw [← hq, he]; norm_num)
  by_cases hx : x < -1
  · refine ⟨negativeSq, analyticAt_negativeSq hx, hne _ (negativeSq_squared _), ?_⟩
    intro z
    simpa only [if_pos hx, one_mul] using
      And.intro (sq_eq_negativeSq_upper z) (sq_eq_negativeSq_lower z)
  · have hxn : -1 < x := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hn)
    by_cases hx1 : x < 1
    · refine ⟨cutSq, analyticAt_cutSq ⟨hxn, hx1⟩, hne _ (cutSq_squared _), ?_⟩
      intro z
      simpa only [if_neg hx, if_pos hx1, neg_one_mul] using And.intro (sq_upper z) (sq_lower z)
    · have hxp : 1 < x := lt_of_le_of_ne (le_of_not_gt hx1) (Ne.symm h1)
      refine ⟨sq, analyticAt_sq_positive hxp, hne _ (sq_squared _), ?_⟩
      intro z
      simp only [if_neg hx, if_neg hx1, one_mul, implies_true, and_self]

theorem IsRow.first_difference_germ {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {x : ℝ} (hn : x ≠ -1) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → (v z 0 - v z 1) / sq z = F z := by
  obtain ⟨G, hG, hj⟩ := hv.jump x hn h0 h1
  obtain ⟨q, hq, hq0, hqrel⟩ := square_root_continuation hn h1
  let ε : ℂ := if x < -1 then 1 else if x < 1 then -1 else 1
  have hε : ε ^ 2 = 1 := by unfold ε; split_ifs <;> norm_num
  have hε0 : ε ≠ 0 := by intro he; rw [he] at hε; norm_num at hε
  have hG₀ := (analyticAt_pi_iff.mp hG) 0
  have hG₁ := (analyticAt_pi_iff.mp hG) 1
  refine ⟨fun z => (G z 0 - G z 1) / q z, (hG₀.sub hG₁).div hq hq0, ?_⟩
  filter_upwards [hj, hq.continuousAt.eventually_ne hq0] with z hz hqz
  intro hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · have he := congrArg (fun u : Fin 4 → ℂ => u 0 - u 1) (hz.2 hi)
    rw [jump_first_difference] at he
    change ε * (v z 0 - v z 1) = G z 0 - G z 1 at he
    rw [(hqrel z).2 hi]
    change (v z 0 - v z 1) / (ε * q z) = (G z 0 - G z 1) / q z
    field_simp [hε0, hqz]
    linear_combination ε * he - (v z 0 - v z 1) * hε
  · rw [(hqrel z).1 hi, hz.1 hi]

#print axioms IsRow.first_sum_germ
#print axioms square_root_continuation
#print axioms IsRow.first_difference_germ

end CatalanCore.Uniform.Decay.Machine.RH.Beta
