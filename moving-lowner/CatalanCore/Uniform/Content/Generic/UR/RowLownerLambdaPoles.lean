module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerRationalPattern
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- The reduced classes must fix both the pole phases and the parity of the prime. -/
def lownerLambdaConductor (S : CauchyScheme) : ℕ :=
  Nat.lcm 2 ((lownerActiveTerms S).lcm fun t => t.1.den)

theorem lownerLambdaConductor_pos (S : CauchyScheme) :
    0 < lownerLambdaConductor S := by
  unfold lownerLambdaConductor
  apply Nat.pos_of_ne_zero
  apply Nat.lcm_ne_zero (by decide)
  exact Finset.lcm_ne_zero_iff.mpr fun t _ => t.1.den_nz

theorem lownerLambdaDen_dvd_conductor {S : CauchyScheme} {t : ℚ × ℕ}
    (ht : t ∈ lownerActiveTerms S) :
    t.1.den ∣ lownerLambdaConductor S :=
  (Finset.dvd_lcm ht).trans (Nat.dvd_lcm_right _ _)

theorem lownerLambda_two_dvd_conductor (S : CauchyScheme) :
    2 ∣ lownerLambdaConductor S :=
  Nat.dvd_lcm_left _ _

/-- The positive representative (N_j(u)) in (B2). The zero residue uses the
right endpoint of the period. -/
def lownerLambdaPoleIndex (s : ℚ) (u : ℕ) : ℕ :=
  let a := ((s.num : ZMod s.den) * (u : ZMod s.den)⁻¹).val
  if a = 0 then s.den else a

theorem lownerLambdaPoleIndex_bounds (s : ℚ) (u : ℕ) :
    0 < lownerLambdaPoleIndex s u ∧ lownerLambdaPoleIndex s u ≤ s.den := by
  let : NeZero s.den := ⟨s.den_nz⟩
  unfold lownerLambdaPoleIndex
  dsimp only
  split
  · exact ⟨s.den_pos, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero ‹_›, (ZMod.val_lt _).le⟩

theorem lownerLambdaPoleIndex_cast (s : ℚ) (u : ℕ) :
    (lownerLambdaPoleIndex s u : ZMod s.den) =
      (s.num : ZMod s.den) * (u : ZMod s.den)⁻¹ := by
  let : NeZero s.den := ⟨s.den_nz⟩
  unfold lownerLambdaPoleIndex
  dsimp only
  split
  · rename_i h
    rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val
      ((s.num : ZMod s.den) * (u : ZMod s.den)⁻¹), h, Nat.cast_zero]
  · exact ZMod.natCast_zmod_val _

theorem lownerLambdaPoleIndex_spec (s : ℚ) {u : ℕ} (hu : u.Coprime s.den) :
    (u : ZMod s.den) * (lownerLambdaPoleIndex s u : ZMod s.den) =
      (s.num : ZMod s.den) := by
  rw [lownerLambdaPoleIndex_cast, mul_left_comm, ZMod.mul_inv_of_unit _
    ((ZMod.isUnit_iff_coprime u s.den).mpr hu), mul_one]

/-- BCF Lemma 1.1. For a fixed reduced class the integer pole numerators run
through one congruence class. Using integers here preserves exact poles of
signed shifts before taking the large-prime limit. -/
theorem lownerLambda_pole_iff_lattice (s : ℚ) {p u i : ℕ}
    (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den]) :
    lownerPoleAt p i s ↔
      ∃ k : ℤ, (s.den : ℤ) * i + s.num =
        (p : ℤ) * ((lownerLambdaPoleIndex s u : ℤ) + (s.den : ℤ) * k) := by
  have hu' := (ZMod.isUnit_iff_coprime u s.den).mpr hu
  have hp' := (ZMod.natCast_eq_natCast_iff p u s.den).mpr hpu
  constructor
  · rintro ⟨N, hN⟩
    have hprod : (u : ZMod s.den) * (N : ZMod s.den) = (s.num : ZMod s.den) := by
      have h := congrArg (fun t : ℤ => (t : ZMod s.den)) hN
      simpa [hp'] using h.symm
    have hNcast : (N : ZMod s.den) = (lownerLambdaPoleIndex s u : ZMod s.den) :=
      hu'.mul_left_cancel (hprod.trans (lownerLambdaPoleIndex_spec s hu).symm)
    have hdiv : (s.den : ℤ) ∣ N - (lownerLambdaPoleIndex s u : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa using sub_eq_zero.mpr hNcast
    obtain ⟨k, hk⟩ := hdiv
    exact ⟨k, by rw [hN]; congr 1; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk⟩

/-- The (B2) period parameter is nonnegative once the prime exceeds the
numerator of the fixed shift. -/
theorem lownerLambda_pole_iff_nat_lattice (s : ℚ) {p u i : ℕ}
    (hp : |s.num| < (p : ℤ)) (hu : u.Coprime s.den) (hpu : p ≡ u [MOD s.den])
    (hnz : (s.den : ℤ) * i + s.num ≠ 0) :
    lownerPoleAt p i s ↔
      ∃ k : ℕ, (s.den : ℤ) * i + s.num =
        (p : ℤ) * ((lownerLambdaPoleIndex s u : ℤ) + (s.den : ℤ) * k) := by
  have hp' : (0 : ℤ) < p := (abs_nonneg _).trans_lt hp
  have hd : (0 : ℤ) ≤ s.den := Int.natCast_nonneg _
  have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg _
  have hbound : (lownerLambdaPoleIndex s u : ℤ) ≤ s.den := by
    exact_mod_cast (lownerLambdaPoleIndex_bounds s u).2
  rw [lownerLambda_pole_iff_lattice s hu hpu]
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : 0 ≤ k := by
      by_contra! h
      have hm : (s.den : ℤ) * k ≤ -(s.den : ℤ) := by
        simpa using (mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hd)
      have hN0 : (lownerLambdaPoleIndex s u : ℤ) + (s.den : ℤ) * k ≠ 0 := by
        intro hzero
        exact hnz (by simpa [hzero] using hk)
      have hN : (lownerLambdaPoleIndex s u : ℤ) + (s.den : ℤ) * k ≤ -1 := by omega
      have hle := mul_le_mul_of_nonneg_left hN hp'.le
      rw [mul_neg_one, ← hk] at hle
      have hnum := neg_abs_le s.num
      have hnon := mul_nonneg hd hi
      omega
    exact ⟨k.toNat, by simpa [Int.toNat_of_nonneg hk0] using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), hk⟩

/-- The pole phase and the fixed shift separate exactly before normalization. -/
theorem lownerLambda_pole_position (s : ℚ) {p u i k : ℕ}
    (h : (s.den : ℤ) * i + s.num =
      (p : ℤ) * ((lownerLambdaPoleIndex s u : ℤ) + (s.den : ℤ) * k)) :
    (i : ℚ) + s = (p : ℚ) * ((lownerLambdaPoleIndex s u : ℚ) / s.den + k) := by
  have hd : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
  have hs : s = (s.num : ℚ) / s.den := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using s.num_divInt_den.symm
  have hh : (s.den : ℚ) * i + (s.num : ℚ) =
      (p : ℚ) * ((lownerLambdaPoleIndex s u : ℚ) + (s.den : ℚ) * k) := by
    exact_mod_cast h
  apply (mul_right_cancel₀ hd)
  calc
    ((i : ℚ) + s) * (s.den : ℚ) = (s.den : ℚ) * i + (s.num : ℚ) := by
      rw [add_mul, show s * (s.den : ℚ) = s.num from (eq_div_iff hd).mp hs, mul_comm (i : ℚ)]
    _ = _ := by
      rw [hh, mul_assoc, add_mul, div_mul_cancel₀ _ hd, mul_comm (k : ℚ)]

end CatalanCore.Uniform.Content.Generic.UR
