module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaLone

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- Length of one residue fibre of a consecutive interval with left end zero. -/
def lownerLambdaExtraLength (l p s : ℕ) : ℕ :=
  l / p + if s < l % p then 1 else 0

theorem lownerLambda_period_lt {l p s k : ℕ} (hp : 0 < p) (hs : s < p) :
    s + p * k < l ↔ k < lownerLambdaExtraLength l p s := by
  have he := Nat.mod_add_div l p
  have hm := Nat.mod_lt l hp
  unfold lownerLambdaExtraLength
  rcases lt_trichotomy k (l / p) with h | h | h
  · have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    exact iff_of_true (by omega) (by omega)
  · subst k
    by_cases hl : s < l % p <;> simp [hl] <;> omega
  · have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    exact iff_of_false (by omega) (by split <;> omega)

/-- The residue fibre enumerates its consecutive period indices. -/
theorem lownerLambdaExtraLength_card (l p s : ℕ) (hp : 0 < p) (hs : s < p) :
    ((Finset.range l).filter (fun t => t % p = s)).card = lownerLambdaExtraLength l p s := by
  rw [← Finset.card_range (lownerLambdaExtraLength l p s)]
  symm
  refine Finset.card_bij (fun k _ => s + p * k) ?_ ?_ ?_
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((lownerLambda_period_lt hp hs).mpr (Finset.mem_range.mp hk)), ?_⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt hs]
  · intro k _ k' _ h
    have he : p * k = p * k' := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hp he
  · intro t ht
    obtain ⟨hlt, hmod⟩ := Finset.mem_filter.mp ht
    have h := Nat.mod_add_div t p
    rw [hmod] at h
    refine ⟨t / p, Finset.mem_range.mpr ((lownerLambda_period_lt hp hs).mp ?_), h⟩
    rw [h]
    exact Finset.mem_range.mp hlt

private theorem lownerLambda_odd_quotient_count (l p : ℕ) (hp : 0 < p) :
    ((Finset.range p).filter (fun s => lownerLambdaExtraLength l p s % 2 = 1)).card =
      if (l / p) % 2 = 0 then l % p else p - l % p := by
  have hm := Nat.mod_lt l hp
  by_cases h : (l / p) % 2 = 0
  · rw [ite_eq_left h, ← Finset.card_range (l % p)]
    congr 1
    ext s
    rw [Finset.mem_filter]
    simp only [Finset.mem_range, lownerLambdaExtraLength]
    by_cases hs : s < l % p
    · have he : (l / p + 1) % 2 = 1 := by omega
      simp [hs, hs.trans hm, he]
    · simp [hs, h]
  · rw [ite_eq_right h, ← Nat.card_Ico]
    congr 1
    ext s
    rw [Finset.mem_filter]
    simp only [Finset.mem_range, Finset.mem_Ico, lownerLambdaExtraLength]
    by_cases hs : s < l % p
    · have he : (l / p + 1) % 2 ≠ 1 := by omega
      simp [hs, he, not_le.mpr hs]
    · have he : (l / p) % 2 = 1 := by omega
      simp [hs, he, le_of_not_gt hs]

/-- Twice the distance of m to the nearest p-multiple counts the odd
classes of the full run of 2m consecutive extras. -/
theorem lownerLambda_odd_extra_count (m p : ℕ) (hp : 0 < p) :
    ((Finset.range p).filter (fun s => lownerLambdaExtraLength (2*m) p s % 2 = 1)).card =
      2 * min (m % p) (p - m % p) := by
  rw [lownerLambda_odd_quotient_count _ _ hp]
  let r := m % p
  let q := m / p
  have hmod := Nat.mod_add_div m p
  change r + p * q = m at hmod
  have hr : r < p := Nat.mod_lt m hp
  have htwice : 2*m = 2*r + p*(2*q) := by
    rw [← hmod]
    ring
  rw [htwice]
  have hd : (2*r + p*(2*q)) / p = 2*r/p + 2*q := by
    exact Nat.add_mul_div_left _ _ hp
  have hm : (2*r + p*(2*q)) % p = (2*r)%p := by simp [Nat.add_mod]
  rw [hd, hm]
  by_cases hsmall : 2*r < p
  · rw [Nat.div_eq_of_lt hsmall, Nat.mod_eq_of_lt hsmall]
    have hz : (0 + 2*q) % 2 = 0 := by omega
    rw [ite_eq_left hz, min_eq_left (by omega)]
  · have ht : 2*r = (2*r-p)+p := by omega
    have hl : 2*r-p < p := by omega
    have hd' : 2*r/p = 1 := by
      conv_lhs => rw [ht]
      simpa using (Nat.add_mul_div_left (2*r-p) 1 hp).trans
        (by rw [Nat.div_eq_of_lt hl, zero_add])
    have hm' : (2*r)%p = 2*r-p := by
      conv_lhs => rw [ht]
      simp [Nat.mod_eq_of_lt hl]
    rw [hd', hm', ite_eq_right (by omega), min_eq_right (by omega)]
    omega

end CatalanCore.Uniform.Content.Generic.UR
