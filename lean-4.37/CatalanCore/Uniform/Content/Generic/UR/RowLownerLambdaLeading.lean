module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPrefix

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- The exact rational contribution at the normalization's leading order. -/
def lownerLambdaLeadingTerm (p i e m : ℕ) (s c : ℚ) : ℚ :=
  if m = e ∧ lownerPoleAt p i s then c * ((p : ℚ) / ((i : ℚ) + s)) ^ m else 0

section Valuation

variable {K : Type*} [Field K] [CharZero K] {v : AddValuation K (WithTop ℤ)}

private theorem lownerLambda_scaled_arm_positive {P c z : K} (hP : v P = 1)
    (hc : 0 ≤ v c) {W e m : ℕ} (hz : z = 0 ∨ v z ≤ (W : ℕ)) (he : m * W < e) :
    1 ≤ v (P ^ e * (c * (z ^ m)⁻¹)) := by
  have hκ : m * W ≤ e - 1 := by omega
  have hnormal : 0 ≤ v (P ^ (e - 1) * (c * (z ^ m)⁻¹)) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one, AddValuation.map_mul,
      ← add_assoc]
    exact nonneg_of_parts hc (HOL.v_inv_pow_ge hz m) hκ
  rw [show P ^ e * (c * (z ^ m)⁻¹) = P * (P ^ (e - 1) * (c * (z ^ m)⁻¹)) by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    ring, AddValuation.map_mul, hP]
  exact le_add_of_nonneg_right hnormal

/-- All terms outside the leading pole order disappear at the first
digit. The statement concerns the actual rational increment. -/
theorem lownerLambda_arm_first_digit {p i e m : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (he : 0 < e) (s c : ℚ) (hc : 0 ≤ v (c : K))
    (hs : ¬ p ∣ s.den)
    (hsmall : ((s.den : ℤ) * (i : ℤ) + s.num).natAbs < p ^ 2)
    (horder : lownerPoleAt p i s → m ≤ e) :
    1 ≤ v ((p : K) ^ e * ((c : K) * (((i : K) + (s : K)) ^ m)⁻¹) -
      (lownerLambdaLeadingTerm p i e m s c : K)) := by
  unfold lownerLambdaLeadingTerm
  by_cases h : m = e ∧ lownerPoleAt p i s
  · obtain ⟨hme, hpol⟩ := h
    subst e
    rw [ite_eq_left (show m = m ∧ lownerPoleAt p i s from ⟨rfl, hpol⟩)]
    push_cast
    rw [div_pow, div_eq_mul_inv]
    have hf : (p : K)^m * ((c : K) * (((i : K) + (s : K))^m)⁻¹) =
        (c : K) * ((p : K)^m * (((i : K) + (s : K))^m)⁻¹) := by ring
    rw [hf, sub_self, AddValuation.map_zero]
    exact le_top
  · rw [ite_eq_right h, Rat.cast_zero, sub_zero]
    by_cases hpol : lownerPoleAt p i s
    · have hm : m < e :=
        lt_of_le_of_ne (horder hpol) (fun heq => h ⟨heq, hpol⟩)
      exact lownerLambda_scaled_arm_positive hP hc (lownerLambda_shift_bulk hp hpv s i hs hsmall)
        (by simpa only [Nat.mul_one] using hm)
    · have hunit : v ((i : K) + (s : K)) = 0 := lownerShiftUnit hpv s hs i hpol
      exact lownerLambda_scaled_arm_positive hP hc (W := 0)
        (Or.inr (by simpa using hunit.le)) (by simpa using he)

/-- Rational first digit of a normalized prefix, before converting pole
indices to the phase model. -/
def lownerLambdaLeadingPrefix (S : CauchyScheme) (p d t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range t, ∑ a ∈ lownerActiveTerms S,
    lownerLambdaLeadingTerm p i d a.2 a.1 (S.netCoeff a.1 a.2)

theorem lownerLambda_prefix_first_digit {p d t : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (hd : 0 < d) (S : CauchyScheme)
    (hden : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den ∧ ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hsmall : ∀ i < t, ∀ a ∈ lownerActiveTerms S,
      ((a.1.den : ℤ) * (i : ℤ) + a.1.num).natAbs < p ^ 2)
    (horder : ∀ i < t, ∀ a ∈ lownerActiveTerms S, lownerPoleAt p i a.1 → a.2 ≤ d) :
    1 ≤ v ((p : K) ^ d * (RatData.ofTerms S.terms).f t - (lownerLambdaLeadingPrefix S p d t : K)) := by
  unfold RatData.f lownerLambdaLeadingPrefix
  simp only [lownerGrouped_eval, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply AddValuation.map_le_sum
  intro i hi
  apply AddValuation.map_le_sum
  intro a ha
  exact lownerLambda_arm_first_digit hp hpv hP hd a.1 _ (lownerRatIntegral hpv _ (hden a ha).2)
    (hden a ha).1 (hsmall i (Finset.mem_range.mp hi) a ha) (horder i (Finset.mem_range.mp hi) a ha)

/-- Rational first digit of the derivative prefix. The free diagonal
coefficient enters only after this digit. -/
def lownerLambdaLeadingDiagonal (S : CauchyScheme) (p d t : ℕ) : ℚ :=
  ∑ i ∈ Finset.range t, ∑ a ∈ lownerActiveTerms S,
    lownerLambdaLeadingTerm p i (d + 1) (a.2 + 1) a.1
      (-(a.2 : ℚ) * S.netCoeff a.1 a.2)

theorem lownerLambda_diagonal_first_digit {p d t : ℕ} (hp : p.Prime) (hpv : PAdicVal v p)
    (hP : v (p : K) = 1) (S : CauchyScheme) (x : K) (hx : 0 ≤ v x)
    (hden : ∀ a ∈ lownerActiveTerms S, ¬ p ∣ a.1.den ∧ ¬ p ∣ (S.netCoeff a.1 a.2).den)
    (hsmall : ∀ i < t, ∀ a ∈ lownerActiveTerms S,
      ((a.1.den : ℤ) * (i : ℤ) + a.1.num).natAbs < p ^ 2)
    (horder : ∀ i < t, ∀ a ∈ lownerActiveTerms S, lownerPoleAt p i a.1 → a.2 ≤ d) :
    1 ≤ v ((p : K) ^ (d + 1) * (x + (RatData.ofTerms S.terms).dsum t) -
      (lownerLambdaLeadingDiagonal S p d t : K)) := by
  have hx' : 1 ≤ v ((p : K) ^ (d + 1) * x) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, hP, nsmul_one]
    have h : (1 : WithTop ℤ) ≤ ((d + 1 : ℕ) : WithTop ℤ) := by
      exact_mod_cast (show 1 ≤ d + 1 by omega)
    exact h.trans (le_add_of_nonneg_right hx)
  rw [mul_add, add_sub_assoc]
  refine (le_min hx' ?_).trans (v.map_add _ _)
  unfold RatData.dsum lownerLambdaLeadingDiagonal
  simp only [lownerGrouped_deriv, Rat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply AddValuation.map_le_sum
  intro i hi
  apply AddValuation.map_le_sum
  intro a ha
  have hc : 0 ≤ v ((-(a.2 : ℚ) * S.netCoeff a.1 a.2 : ℚ) : K) := by
    push_cast
    rw [AddValuation.map_mul, AddValuation.map_neg]
    exact add_nonneg (hpv.nat_nonneg _) (lownerRatIntegral hpv _ (hden a ha).2)
  have h := lownerLambda_arm_first_digit (v := v) hp hpv hP (e := d + 1) (m := a.2 + 1)
    (Nat.succ_pos _) a.1 (-(a.2 : ℚ) * S.netCoeff a.1 a.2) hc
    (hden a ha).1 (hsmall i (Finset.mem_range.mp hi) a ha)
    (fun hpol => Nat.succ_le_succ (horder i (Finset.mem_range.mp hi) a ha hpol))
  simpa only [Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast, neg_mul] using h

end Valuation
end CatalanCore.Uniform.Content.Generic.UR
