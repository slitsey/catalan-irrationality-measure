module

public import OAI.NumberTheory.Catalan.Arithmetic.OddPrimeFilterDigits
public import OAI.NumberTheory.Catalan.Arithmetic.OddPrimeWeight
import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

namespace CatalanCore.GNV

open OAI.InternalCatalan Polynomial

/-- The reduction mod `p` of the central coefficient `C(2l,l)/4^l`. -/
noncomputable def cbar (p : ℕ) [Fact p.Prime] (l : ℕ) : ZMod p :=
  ((2 * l).choose l : ZMod p) / (4 : ZMod p) ^ l

theorem cbar_eq_zero_of_carry {p : ℕ} [hp : Fact p.Prime] (l : ℕ) (hl : p ≤ 2 * (l % p)) :
    cbar p l = 0 := by
  unfold cbar
  have hlt : l % p < p := Nat.mod_lt _ hp.out.pos
  have hmod : (2 * l) % p = 2 * (l % p) - p := by
    have h1 : l % p + p * (l / p) = l := Nat.mod_add_div l p
    have h2 : p * (2 * (l / p) + 1) = 2 * (p * (l / p)) + p := by ring
    have h3 : 2 * l = (2 * (l % p) - p) + p * (2 * (l / p) + 1) := by omega
    rw [h3, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * l) (k := l)
  have hc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
  rw [hmod, Nat.cast_mul] at hc
  have hz : (2 * (l % p) - p).choose (l % p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hz] at hc
  rw [hc]
  simp

/-- Lemma C of the paper in coefficient form: the central coefficient at `l`
is the weight coefficient at the low digit times the central coefficient at the
high part, and vanishes at carries. -/
theorem cbar_digit {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (l : ℕ) :
    cbar p l = if 2 * (l % p) < p then
      (oddPrimeWeight p).coeff (2 * (l % p)) * cbar p (l / p) else 0 := by
  by_cases h : 2 * (l % p) < p
  · rw [ite_eq_left h, oddPrimeWeight_coeff_central hp2 h]
    unfold cbar
    rw [centralCoeff_finite_digit_no_carry h]
    ring
  · rw [ite_eq_right h]
    exact cbar_eq_zero_of_carry l (by omega)

end CatalanCore.GNV
