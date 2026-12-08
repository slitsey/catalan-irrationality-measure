module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaBC0

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- A lone double before the first pole in the contiguous a = 0 core.
The prefix at node t only uses pole arguments strictly below t. -/
def lownerLambdaLoneDoubles (n p k : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun t => t ≤ k ∧
    ∀ s < n, s ≡ t [MOD p] → s = t

private theorem lownerLambda_lone_iff {n p t : ℕ} (hp : 0 < p) (ht : t < n) :
    (∀ s < n, s ≡ t [MOD p] → s = t) ↔
      t < p ∧ n ≤ t + p := by
  constructor
  · intro h
    have htp : t < p := by
      by_contra! hge
      have hmod := Nat.mod_lt t hp
      have he := h (t % p) (hmod.trans_le (hge.trans ht.le))
        (by simp [Nat.ModEq])
      omega
    refine ⟨htp, ?_⟩
    by_contra! hlt
    have he := h (t + p) hlt (by simp [Nat.ModEq])
    omega
  · rintro ⟨htp, hnp⟩ s hs hc
    have he : s % p = t := (show s % p = t % p from hc).trans (Nat.mod_eq_of_lt htp)
    have hdiv := Nat.mod_add_div s p
    rw [he] at hdiv
    by_contra hne
    have hq : 1 ≤ s / p := by
      by_contra! hq
      have h0 : s / p = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hq)
      simp [h0] at hdiv
      exact hne hdiv.symm
    have hmul := Nat.mul_le_mul_left p hq
    rw [Nat.mul_one] at hmul
    omega

/-- The exact integer interval whose normalized length occurs in BC0. -/
theorem lownerLambdaLoneDoubles_eq_Ico (n p k : ℕ) (hp : 0 < p) :
    lownerLambdaLoneDoubles n p k = Finset.Ico (n - p) (min n (min p (k + 1))) := by
  ext t
  simp only [lownerLambdaLoneDoubles, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
  constructor
  · rintro ⟨ht, hk, hsingle⟩
    obtain ⟨htp, htail⟩ := (lownerLambda_lone_iff hp ht).mp hsingle
    exact ⟨by omega, ht, htp, by omega⟩
  · rintro ⟨hl, hn, hp', hk⟩
    exact ⟨hn, by omega, (lownerLambda_lone_iff hp hn).mpr ⟨hp', by omega⟩⟩

theorem lownerLambdaLoneDoubles_card (n p k : ℕ) (hp : 0 < p) :
    (lownerLambdaLoneDoubles n p k).card = min n (min p (k + 1)) - (n - p) := by
  rw [lownerLambdaLoneDoubles_eq_Ico n p k hp, Nat.card_Ico]

end CatalanCore.Uniform.Content.Generic.UR
