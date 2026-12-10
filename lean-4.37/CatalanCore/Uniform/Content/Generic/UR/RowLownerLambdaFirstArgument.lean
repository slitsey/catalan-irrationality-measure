module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPattern

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- Before scaling, the first positive-period pole of each arm is shifted
by its original rational translate. -/
def lownerLambdaFirstArgument (S : CauchyScheme) (p u : ℕ)
    (hS : (lownerActiveTerms S).Nonempty) : ℚ :=
  ((lownerActiveTerms S).image fun a => (p : ℚ) * lownerLambdaPhase a.1 u - a.1).min'
    (hS.image _)

theorem lownerLambdaFirstArgument_le (S : CauchyScheme) (p u : ℕ)
    {a : ℚ × ℕ} (ha : a ∈ lownerActiveTerms S) :
    lownerLambdaFirstArgument S p u ⟨a, ha⟩ ≤ (p : ℚ) * lownerLambdaPhase a.1 u - a.1 :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)

/-- The error in replacing the first pole by p times its phase is bounded
by the largest fixed translation, uniformly in the reduced class. -/
theorem lownerLambdaFirstArgument_error (S : CauchyScheme) (p u : ℕ)
    (hS : (lownerActiveTerms S).Nonempty) {B : ℚ}
    (hB : ∀ a ∈ lownerActiveTerms S, |a.1| ≤ B) :
    |lownerLambdaFirstArgument S p u hS - (p : ℚ) * lownerLambdaFirstPhase S u hS| ≤ B := by
  classical
  obtain ⟨a, ha, harg⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((lownerActiveTerms S).image fun a => (p : ℚ) * lownerLambdaPhase a.1 u - a.1)
      (hS.image _))
  change (p : ℚ) * lownerLambdaPhase a.1 u - a.1 = lownerLambdaFirstArgument S p u hS at harg
  obtain ⟨b, hb, hphase⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((lownerActiveTerms S).image fun a => lownerLambdaPhase a.1 u) (hS.image _))
  change lownerLambdaPhase b.1 u = lownerLambdaFirstPhase S u hS at hphase
  have ha' := mul_le_mul_of_nonneg_left (lownerLambdaFirstPhase_le S u ha)
    (show 0 ≤ (p : ℚ) by positivity)
  have hb' := lownerLambdaFirstArgument_le S p u hb
  rw [hphase] at hb'
  rcases abs_le.mp (hB a ha) with ⟨_, haB⟩
  rcases abs_le.mp (hB b hb) with ⟨hbB, _⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Replacing the first pole by its zero-shift model incurs O(1/n) in the
normalized coordinate, including at a tie between first phases. -/
theorem lownerLambdaFirstArgument_scaled_error (S : CauchyScheme) {n : ℕ} (hn : 0 < n)
    (p u : ℕ) (hS : (lownerActiveTerms S).Nonempty) {B : ℚ}
    (hB : ∀ a ∈ lownerActiveTerms S, |a.1| ≤ B) :
    |(lownerLambdaFirstArgument S p u hS : ℝ) / n -
      (p : ℝ) / n * (lownerLambdaFirstPhase S u hS : ℝ)| ≤ (B : ℝ) / n := by
  have h := lownerLambdaFirstArgument_error S p u hS hB
  have hr : |(lownerLambdaFirstArgument S p u hS : ℝ) -
      (p : ℝ) * (lownerLambdaFirstPhase S u hS : ℝ)| ≤ (B : ℝ) := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right hr hn'.le

/-- Below the minimum of the signed first arguments no active arm has a
pole. The reduction to the positive lattice uses the compiled domain. -/
theorem lownerLambda_no_pole_before (S : CauchyScheme) (hD : S.Defined) {p u i : ℕ}
    (hu : u.Coprime (lownerLambdaConductor S)) (hpu : p ≡ u [MOD lownerLambdaConductor S])
    {a : ℚ × ℕ} (ha : a ∈ lownerActiveTerms S) (hlarge : |a.1.num| < (p : ℤ))
    (hi : (i : ℚ) < lownerLambdaFirstArgument S p u ⟨a, ha⟩) :
    ¬ lownerPoleAt p i a.1 := by
  have hdvd := lownerLambdaDen_dvd_conductor ha
  have hnz : (a.1.den : ℤ) * i + a.1.num ≠ 0 := by
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨t, ht, hta⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have hn : (i : ℚ) + a.1 ≠ 0 := by
      rw [← hta] at hc ⊢
      exact hD.node_ne ht hc i
    intro hz
    have he : (a.1.den : ℚ) * i + (a.1.num : ℚ) = 0 := by exact_mod_cast hz
    have hden : (a.1.den : ℚ) ≠ 0 := by exact_mod_cast a.1.den_nz
    apply hn
    apply mul_right_cancel₀ hden
    rw [zero_mul, add_mul, show a.1 * (a.1.den : ℚ) = a.1.num from
      (eq_div_iff hden).mp (by simpa [Rat.divInt_eq_div] using a.1.num_divInt_den.symm),
      mul_comm (i : ℚ)]
    exact he
  intro h
  obtain ⟨k, hk⟩ :=
    (lownerLambda_pole_iff_nat_lattice a.1 hlarge (hu.of_dvd_right hdvd) (hpu.of_dvd hdvd) hnz).mp h
  have hpos := lownerLambda_pole_position a.1 hk
  have he : (p : ℚ) * lownerLambdaPhase a.1 u - a.1 ≤ i := by
    have hn : 0 ≤ (p : ℚ) * k := by positivity
    unfold lownerLambdaPhase
    linarith [show (p : ℚ) * ((lownerLambdaPoleIndex a.1 u : ℚ) / a.1.den + k) =
      (p : ℚ) * ((lownerLambdaPoleIndex a.1 u : ℚ) / a.1.den) + (p : ℚ) * k by ring]
  exact (not_lt_of_ge ((lownerLambdaFirstArgument_le S p u ha).trans he)) hi

/-- Every nonnegative period in the ordinary pole lattice occurs at an
actual integer increment. The numerator hypothesis allows signed and
integer-separated shifts. -/
theorem lownerLambda_has_lattice_pole (s : ℚ) {p u : ℕ} (k : ℕ)
    (hp : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den]) :
    ∃ i : ℕ, lownerPoleAt p i s ∧ (i : ℚ) + s = (p : ℚ) * (lownerLambdaPhase s u + k) := by
  let N := (lownerLambdaPoleIndex s u : ℤ) + (s.den : ℤ) * (k : ℤ)
  let z := (p : ℤ) * N - s.num
  have hp' : (0 : ℤ) < p := (abs_nonneg _).trans_lt hp
  have hN : (1 : ℤ) ≤ N := by
    have hi : (1 : ℤ) ≤ lownerLambdaPoleIndex s u := by
      exact_mod_cast (lownerLambdaPoleIndex_bounds s u).1
    have hk : 0 ≤ (s.den : ℤ) * (k : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    exact hi.trans (le_add_of_nonneg_right hk)
  have hz : 0 ≤ z := by
    have h := mul_le_mul_of_nonneg_left hN hp'.le
    rw [mul_one] at h
    have han := le_abs_self s.num
    dsimp only [z]
    omega
  have hzmod : (z : ZMod s.den) = 0 := by
    unfold z N
    have h := (ZMod.natCast_eq_natCast_iff p u s.den).mpr hpu
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero, h, lownerLambdaPoleIndex_spec s hu, sub_self]
  obtain ⟨i, hi⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z s.den).mp hzmod
  have hi₀ : 0 ≤ i := by
    by_contra! hn
    have hd : (0 : ℤ) < s.den := by exact_mod_cast s.den_pos
    have hh := mul_neg_of_pos_of_neg hd hn
    exact (not_lt_of_ge (hi ▸ hz)) hh
  have he : (s.den : ℤ) * (i.toNat : ℤ) + s.num = (p : ℤ) * N := by
    rw [Int.toNat_of_nonneg hi₀, ← hi]
    dsimp only [z]
    omega
  exact ⟨i.toNat, ⟨N, he⟩, lownerLambda_pole_position s he⟩

end CatalanCore.Uniform.Content.Generic.UR
