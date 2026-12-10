module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Params
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open Filter Topology

def cutoff (s : ℚ) (L : ℕ) : ℚ := 1 / 2 ^ (s.den * L)

def tailBudget (C s : ℚ) (L : ℕ) : ℚ :=
  4 * C * s.den / ((s.den - s.num).toNat * 2 ^ (L * (s.den - s.num).toNat))

theorem cutoff_bounds (s : ℚ) {L : ℕ} (hL : 2 ≤ L) :
    0 < (cutoff s L : ℝ) ∧ (cutoff s L : ℝ) < 1 / 2 := by
  have hN : 2 ≤ s.den * L := by nlinarith [s.pos]
  have hp : (4 : ℚ) ≤ 2 ^ (s.den * L) := by
    calc
      _ = (2 : ℚ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hN
  have he : 0 < cutoff s L ∧ cutoff s L < 1 / 2 := by
    dsimp [cutoff]
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity : (0 : ℚ) < 2 ^ (s.den * L))]
      linarith
  refine ⟨by exact_mod_cast he.1, ?_⟩
  have hh : (cutoff s L : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr he.2
  norm_num at hh
  exact hh

theorem exponent_data {s : ℚ} (hs : s < 1) :
    0 < (s.den - s.num).toNat ∧
      ((s.den - s.num).toNat : ℝ) = (s.den : ℝ) * (1 - (s : ℝ)) := by
  have hd : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have hsR : (s : ℝ) < 1 := by exact_mod_cast hs
  rw [Rat.cast_def] at hsR
  have hn : (s.num : ℝ) < s.den := (div_lt_one hd).mp hsR
  have hnI : s.num < (s.den : ℤ) := by exact_mod_cast hn
  have huI : 0 < (s.den : ℤ) - s.num := sub_pos.mpr hnI
  refine ⟨by omega, ?_⟩
  have hu : (((s.den : ℤ) - s.num).toNat : ℝ) = (s.den : ℝ) - s.num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg huI.le, Int.cast_sub, Int.cast_natCast]
  rw [hu, Rat.cast_def]
  field_simp

theorem tailBudget_eq (C : ℚ) {s : ℚ} (hs : s < 1) (L : ℕ) :
    (tailBudget C s L : ℝ) = 4 * C * (cutoff s L : ℝ) ^ (1 - (s : ℝ)) / (1 - (s : ℝ)) := by
  obtain ⟨hu, hrel⟩ := exponent_data hs
  let u := (s.den - s.num).toNat
  have hd : (0 : ℝ) < s.den := by exact_mod_cast s.pos
  have he : ((s.den * L : ℕ) : ℝ) * (1 - (s : ℝ)) = ((L * u : ℕ) : ℝ) := by
    push_cast
    dsimp [u]
    rw [hrel]
    ring
  have hpow : (cutoff s L : ℝ) ^ (1 - (s : ℝ)) = ((2 : ℝ) ^ (L * u))⁻¹ := by
    have hcut : (cutoff s L : ℝ) = ((2 : ℝ) ^ (s.den * L))⁻¹ := by
      norm_num [cutoff]
    rw [hcut, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), he, Real.rpow_natCast]
  have hdiff : 1 - (s : ℝ) = (u : ℝ) / s.den := by
    apply (eq_div_iff (ne_of_gt hd)).mpr
    dsimp [u]
    linarith [hrel]
  rw [hpow, hdiff]
  simp only [tailBudget, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow]
  dsimp [u]
  field_simp

theorem tailBudget_tendsto (C : ℚ) {s : ℚ} (hs : s < 1) :
    Tendsto (fun L : ℕ => (tailBudget C s L : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hu, hrel⟩ := exponent_data hs
  let u := (s.den - s.num).toNat
  have hp : (1 : ℝ) < 2 ^ u := one_lt_pow₀ (by norm_num) (by exact hu.ne')
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ u)⁻¹)
    ((inv_lt_one₀ (by positivity)).mpr hp)
  have he : (fun L : ℕ => (tailBudget C s L : ℝ)) =
      fun L => (4 * (C : ℝ) * s.den / u) * (((2 : ℝ) ^ u)⁻¹) ^ L := by
    funext L
    simp only [tailBudget, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow]
    rw [inv_pow, ← pow_mul, Nat.mul_comm u L]
    dsimp [u]
    field_simp
  rw [he]
  simpa using ht.const_mul (4 * (C : ℝ) * s.den / u)

end CatalanCore.Uniform.Decay.Machine.ProgramAux
