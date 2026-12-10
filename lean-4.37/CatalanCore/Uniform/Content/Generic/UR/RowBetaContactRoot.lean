module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial

def betaRootExponent (p : ℕ) : ℕ :=
  let m := (p - 1) / 2
  p * (m + 1) - m

noncomputable def betaContactRoot (p : ℕ) : (ZMod p)[X] := (1 - X^2) ^ betaRootExponent p

noncomputable def betaToothContactRoot (p : ℕ) : (ZMod p)[X] :=
  (1 - X ^ (2*p)) ^ ((p - 1)/2 + 1)

theorem betaRootExponent_add (p : ℕ) (hp : 0 < p) :
    (p - 1)/2 + betaRootExponent p = p * ((p - 1)/2 + 1) := by
  dsimp only [betaRootExponent]
  have hp' : 1 ≤ p := hp
  have h := Nat.mul_le_mul_right ((p - 1)/2 + 1) hp'
  simp only [one_mul] at h
  omega

theorem betaRootExponent_double (p : ℕ) [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    2 * betaRootExponent p = p*p + 1 := by
  let m := (p - 1)/2
  have hp' : p = 2*m+1 := by
    have h := hp.out.mod_two_eq_one_iff_ne_two.mpr hp₂
    dsimp [m]
    omega
  have h := betaRootExponent_add p hp.out.pos
  change m + betaRootExponent p = p*(m+1) at h
  nlinarith only [h, hp', congrArg (fun j : ℕ => p*j) hp']

theorem betaContactRoot_constant (p : ℕ) : (betaContactRoot p).coeff 0 = 1 := by
  simp [betaContactRoot, coeff_zero_eq_eval_zero]

/-- Multiplication by the first-digit weight moves the contact root
entirely to powers of `X^p`. -/
theorem betaContactRoot_tooth {p : ℕ} [hp : Fact p.Prime] :
    (1 - X^2 : (ZMod p)[X]) ^ ((p-1)/2) * betaContactRoot p = betaToothContactRoot p := by
  rw [betaContactRoot, betaToothContactRoot, ← pow_add, betaRootExponent_add p hp.out.pos, pow_mul]
  rw [sub_pow_char, one_pow, ← pow_mul]

/-- A polynomial representative of the square root of `1-X²`
through the whole finite digit range. Its definition uses no division. -/
theorem betaContactRoot_sq_mod {p L : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) (hL : L ≤ 2*(p*p)) :
    (X : (ZMod p)[X])^L ∣ (betaContactRoot p)^2 - (1 - X^2) := by
  have hpow : (1 - X^2 : (ZMod p)[X])^(p*p) = 1 - X^(2*(p*p)) := by
    have h₁ : (1 - X^2 : (ZMod p)[X])^p = 1-X^(2*p) := by
      rw [sub_pow_char, one_pow, ← pow_mul]
    rw [pow_mul, h₁, sub_pow_char, one_pow, ← pow_mul, Nat.mul_assoc]
  have hsq : (betaContactRoot p)^2 - (1 - X^2) =
      -(X : (ZMod p)[X])^(2*(p*p)) * (1 - X^2) := by
    rw [betaContactRoot, ← pow_mul, Nat.mul_comm (betaRootExponent p) 2, betaRootExponent_double p hp₂,
      pow_add, pow_one, hpow]
    ring
  rw [hsq, neg_mul]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hL) _)

end CatalanCore.Uniform.Content.Generic.UR
