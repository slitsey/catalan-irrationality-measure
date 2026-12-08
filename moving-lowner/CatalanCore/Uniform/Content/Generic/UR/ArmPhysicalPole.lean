module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaDigitMatch
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPoles

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

/-- The unshifted numerator is tested at k + G, while the physical pole is at k. -/
theorem armPhysical_pole_iff (a : ℚ) {p u G i : ℕ}
    (hp : |a.num| < (p : ℤ)) (hu : u.Coprime a.den) (hpu : p ≡ u [MOD a.den])
    (hne : (a.den : ℤ) * (i + G : ℕ) + a.num ≠ 0) :
    lownerPoleAt p (i + G) a ↔
      ∃ k : ℕ, (i : ℚ) = (p : ℚ) * (lownerLambdaPhase a u + k) - (G : ℚ) - a := by
  rw [lownerLambda_pole_iff_nat_lattice a hp hu hpu hne]
  constructor
  · rintro ⟨k, hk⟩
    have h := lownerLambda_pole_position a hk
    refine ⟨k, ?_⟩
    simp only [Nat.cast_add] at h
    change (i : ℚ) + G + a = (p : ℚ) * (lownerLambdaPhase a u + k) at h
    linarith only [h]
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have ha : (a.num : ℚ) / (a.den : ℚ) = a := Rat.num_div_den a
    have hda := (div_eq_iff hd).mp ha
    have hg : (i : ℚ) + (G : ℚ) + a = (p : ℚ) * (lownerLambdaPhase a u + k) := by
      linarith only [hk]
    have hm := congrArg (fun x : ℚ => x * (a.den : ℚ)) hg
    have hθ : lownerLambdaPhase a u * (a.den : ℚ) = lownerLambdaPoleIndex a u :=
      div_mul_cancel₀ _ hd
    rw [add_mul, add_mul, ← hda, mul_assoc, add_mul, hθ] at hm
    exact_mod_cast (show (a.den : ℚ) * ((i + G : ℕ) : ℚ) + (a.num : ℚ) =
      (p : ℚ) * ((lownerLambdaPoleIndex a u : ℚ) + (a.den : ℚ) * k) from by
        push_cast
        linarith only [hm])

/-- In rank coordinates the floor and the original fractional offset have
    total error at most one lattice spacing. -/
theorem armPhysical_pole_offset (a g : ℚ) (p u k r : ℕ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hg : 0 ≤ g) (hr : 0 < r) :
    |((p : ℚ) * (lownerLambdaPhase a u + k) -
        ((⌊g * (r : ℚ)⌋₊ : ℕ) : ℚ) - a) -
      ((lownerLambdaPhase a u + k) * ((p : ℚ) / r) - g) * r| ≤ 1 := by
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hf := Nat.floor_le (mul_nonneg hg (by positivity : (0 : ℚ) ≤ r))
  have hf' := Nat.lt_floor_add_one (g * (r : ℚ))
  have h : ((p : ℚ) * (lownerLambdaPhase a u + k) -
        ((⌊g * (r : ℚ)⌋₊ : ℕ) : ℚ) - a) -
      ((lownerLambdaPhase a u + k) * ((p : ℚ) / r) - g) * r =
      g * r - ((⌊g * (r : ℚ)⌋₊ : ℕ) : ℚ) - a := by
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hr']
    ring
  rw [h, abs_le]
  exact ⟨by linarith only [hf, ha'], by linarith only [hf', ha]⟩

section FirstDigit

/-- Shift the finite interval of the ordinary pole sum. The lower prefix has
    no poles when the bulk cutoff is past the translated head. -/
theorem armPhysical_leading_period_sum (s c : ℚ) {p u t G N e m : ℕ} {η : ℝ}
    (hp : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den])
    (hN : 0 < N) (hη : η < N)
    (hnz : ∀ i < G + t, (s.den : ℤ) * i + s.num ≠ 0)
    (hnopre : ∀ i < G, ¬ lownerPoleAt p i s)
    (hcut : ∀ k : ℕ, (p : ℚ) * (lownerLambdaPhase s u + k) - s < G + t ↔
      (lownerLambdaPhase s u : ℝ) + k < η) :
    (∑ i ∈ range t, lownerLambdaLeadingTerm p (G + i) e m s c) =
      if m = e then ∑ k ∈ range N,
        if (lownerLambdaPhase s u : ℝ) + k < η then
          c * (lownerLambdaPhase s u + k)⁻¹ ^ m else 0
      else 0 := by
  classical
  let j := N - 1
  let w := η - (j : ℝ)
  have hj : j + 1 = N := by dsimp [j]; omega
  have hw : w < 1 := by
    have hh : (j : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hj
    dsimp [w]
    linarith only [hη, hh]
  have heq : w + j = η := by dsimp [w]; ring
  have hcz (k : ℕ) : (p : ℚ) * (lownerLambdaPhase s u + k) - s < ((G + t : ℕ) : ℚ) ↔
      (lownerLambdaPhase s u : ℝ) + k < w + j := by
    rw [heq]
    simpa only [Nat.cast_add] using hcut k
  have hup := lownerLambda_leading_period_sum (p := p) (u := u) (t := G + t)
    (j := j) (e := e) (m := m) s c hp hu hpu hw hnz hcz
  have hzero : (∑ i ∈ range G, lownerLambdaLeadingTerm p i e m s c) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [lownerLambdaLeadingTerm, hnopre i (mem_range.mp hi)]
  rw [Finset.sum_range_add, hzero, zero_add, hj, heq] at hup
  simpa only [Nat.add_comm] using hup

#print axioms armPhysical_pole_iff
#print axioms armPhysical_pole_offset
#print axioms armPhysical_leading_period_sum

end FirstDigit

/-- A bounded endpoint displacement preserves either strict comparison away
from its integer strip. This is the translated row margin argument. -/
theorem armPhysical_compare_of_margin {a b t B : ℚ}
    (h : |a - b| ≤ B) (ht : B < |t - b|) :
    (a < t ↔ b < t) ∧ (t < a ↔ t < b) := by
  rw [abs_le] at h
  rcases le_total b t with hbt | htb
  · rw [abs_of_nonneg (sub_nonneg.mpr hbt)] at ht
    have hb : b < t := by linarith only [ht, h.1, h.2]
    have ha : a < t := by linarith only [ht, h.2]
    simp [ha, hb, not_lt_of_gt ha, not_lt_of_gt hb]
  · rw [abs_of_nonpos (sub_nonpos.mpr htb)] at ht
    have hb : t < b := by linarith only [ht, h.1, h.2]
    have ha : t < a := by linarith only [ht, h.1]
    simp [ha, hb, not_lt_of_gt ha, not_lt_of_gt hb]

/-- Compare a physical prefix endpoint with the exact pole coordinate from
the expression's reciprocal floor. The hypothesis is a one-unit strip. -/
theorem armPhysical_pole_cut (s g : ℚ) (p u k n : ℕ) (t : ℚ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hg : 0 ≤ g) (hn : 0 < n)
    (hAway : 1 < |t - ((lownerLambdaPhase s u + k) * ((p : ℚ) / n) - g) * n|) :
    let actual := (p : ℚ) * (lownerLambdaPhase s u + k) -
      ((⌊g * (n : ℚ)⌋₊ : ℕ) : ℚ) - s
    let nominal := ((lownerLambdaPhase s u + k) * ((p : ℚ) / n) - g) * n
    (actual < t ↔ nominal < t) ∧ (t < actual ↔ t < nominal) :=
  armPhysical_compare_of_margin (armPhysical_pole_offset s g p u k n hs hs' hg hn) hAway

#print axioms armPhysical_pole_cut

end CatalanCore.Uniform.Content.Generic.UR
