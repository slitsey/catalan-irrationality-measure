module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaLeading
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPhaseMatch

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- The first digit of one arm, summed over its phase periods. -/
theorem lownerLambda_leading_period_sum (s c : ℚ) {p u t j e m : ℕ} {w : ℝ}
    (hp : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den])
    (hw : w < 1) (hnz : ∀ i < t, (s.den : ℤ) * i + s.num ≠ 0)
    (hcut : ∀ k : ℕ, (p : ℚ) * (lownerLambdaPhase s u + k) - s < t ↔
      (lownerLambdaPhase s u : ℝ) + k < w + j) :
    (∑ i ∈ Finset.range t, lownerLambdaLeadingTerm p i e m s c) =
      if m = e then ∑ k ∈ Finset.range (j + 1),
        if (lownerLambdaPhase s u : ℝ) + k < w + j then c * (lownerLambdaPhase s u + k)⁻¹ ^ m else 0
      else 0 := by
  classical
  by_cases hm : m = e
  · rw [ite_eq_left hm]
    let F := fun i : ℕ => c * ((p : ℚ) / ((i : ℚ) + s)) ^ m
    have hu' := lownerLambda_phase_pole_sum s hp hu hpu hw hnz hcut F
    simp only [Finset.sum_filter] at hu'
    calc
      _ = ∑ i ∈ Finset.range t, if lownerPoleAt p i s then F i else 0 := by
        simp [lownerLambdaLeadingTerm, F, hm]
      _ = ∑ k ∈ Finset.range (j + 1),
          if (lownerLambdaPhase s u : ℝ) + k < w + j then F (lownerLambdaPolePlace s p u k) else 0 :=
        hu'
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hz : 0 < lownerLambdaPhase s u + (k : ℚ) :=
          add_pos_of_pos_of_nonneg (lownerLambdaPhase_bounds s u).1 (Nat.cast_nonneg _)
        have hp₀ : (p : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast ((abs_nonneg s.num).trans_lt hp))
        have hf := (lownerLambdaPolePlace_spec s k hp hu hpu).2
        have hratio :
            (p : ℚ) / ((lownerLambdaPolePlace s p u k : ℚ) + s) =
              (lownerLambdaPhase s u + (k : ℚ))⁻¹ := by
          rw [hf]
          field_simp [hp₀, hz.ne']
        rw [show F (lownerLambdaPolePlace s p u k) = c * (lownerLambdaPhase s u + k)⁻¹ ^ m by
          unfold F
          rw [hratio]]
  · simp [lownerLambdaLeadingTerm, hm]

/-- The exact prefix and diagonal first digits are the two rational
coordinates of the node pattern on a residue away from the cuts. -/
theorem lownerLambda_nodeDigits_match (S : CauchyScheme) {p u d t j : ℕ} {w : ℝ}
    (hu : u.Coprime (lownerLambdaConductor S)) (hpu : p ≡ u [MOD lownerLambdaConductor S])
    (hw : w < 1) (hlarge : ∀ a ∈ lownerActiveTerms S, |a.1.num| < (p : ℤ))
    (hnz : ∀ a ∈ lownerActiveTerms S, ∀ i < t, (a.1.den : ℤ) * i + a.1.num ≠ 0)
    (hcut : ∀ a ∈ lownerActiveTerms S, ∀ k : ℕ, (p : ℚ) * (lownerLambdaPhase a.1 u + k) - a.1 < t ↔
      (lownerLambdaPhase a.1 u : ℝ) + k < w + j) :
    lownerLambdaNodeDigits S u d w j =
      (lownerLambdaLeadingPrefix S p d t, lownerLambdaLeadingDiagonal S p d t) := by
  classical
  have hterm (a : ℚ × ℕ) (ha : a ∈ lownerActiveTerms S) (e m : ℕ) (c : ℚ) :=
    lownerLambda_leading_period_sum (e := e) (m := m) a.1 c (hlarge a ha)
      (hu.of_dvd_right (lownerLambdaDen_dvd_conductor ha))
      (hpu.of_dvd (lownerLambdaDen_dvd_conductor ha)) hw (hnz a ha) (hcut a ha)
  apply Prod.ext
  · unfold lownerLambdaNodeDigits lownerLambdaLeadingPrefix
    conv_rhs => rw [Finset.sum_comm]
    simp only [Prod.fst_sum, Finset.sum_filter]
    symm
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hterm a ha]
    by_cases h : a.2 = d <;> simp [h, Prod.fst_sum, apply_ite, Rat.cast_add, Rat.cast_natCast]
  · unfold lownerLambdaNodeDigits lownerLambdaLeadingDiagonal
    conv_rhs => rw [Finset.sum_comm]
    simp only [Prod.snd_sum, Finset.sum_filter]
    symm
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hterm a ha]
    by_cases h : a.2 = d <;> simp [h, Prod.snd_sum, apply_ite, Rat.cast_add, Rat.cast_natCast, neg_mul]

end CatalanCore.Uniform.Content.Generic.UR
