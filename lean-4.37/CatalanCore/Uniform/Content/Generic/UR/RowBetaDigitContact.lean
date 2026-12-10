module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaContactRoot
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDigitPair
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaLocalContact
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial OAI.InternalCatalan CatalanMeasure.Parametric CatalanMeasure.GenD

noncomputable section

private theorem coePowerSeries_dvd_iff {K : Type*} [CommRing K] (f : K[X]) (L : ℕ) :
    PowerSeries.X^L ∣ (f : PowerSeries K) ↔ X^L ∣ f := by
  rw [PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  simp only [Polynomial.coeff_coe]

private theorem betaRoot_unique_below {p L : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2)
    {a b : PowerSeries (ZMod p)} (ha : PowerSeries.constantCoeff a = 1)
    (hb : PowerSeries.constantCoeff b = 1)
    (hs : PowerSeries.X^L ∣ a^2-b^2) :
    PowerSeries.X^L ∣ a-b := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp₂ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.out.ne_one)
  have hab : IsUnit (a+b) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    rw [map_add, ha, hb, one_add_one_eq_two]
    exact isUnit_iff_ne_zero.mpr (by simpa using htwo))
  rw [sq_sub_sq] at hs
  obtain ⟨u, hu⟩ := hab
  rw [← hu] at hs
  have ht := dvd_mul_of_dvd_left hs (↑u⁻¹ : PowerSeries (ZMod p))
  simpa [mul_assoc] using ht

private theorem betaLocalPoly_residue {p : ℕ} [Fact p.Prime] (f : ℤ[X]) :
    PowerSeries.map (betaOddCoefficientResidue p) (betaLocalPoly p f) =
      (f.map (Int.castRingHom (ZMod p)) : (ZMod p)[X]) := by
  ext j
  simp [betaLocalPoly, betaOddCoefficientResidue, palindromicRatResidue_intCast]

/-- The odd residue of the actual local contact root agrees with
the explicit finite polynomial through the required range. -/
theorem betaLocalRootReduction_congr {p L : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (hL : L ≤ 2*(p*p)) :
    PowerSeries.X^L ∣
      PowerSeries.map (betaOddCoefficientResidue p) (betaLocalRoot p hp₂) -
        ((betaContactRoot p : (ZMod p)[X]) : PowerSeries (ZMod p)) := by
  let B := PowerSeries.map (betaOddCoefficientResidue p) (betaLocalRoot p hp₂)
  let b : PowerSeries (ZMod p) := betaContactRoot p
  have hb : PowerSeries.X^L ∣ b^2-(1-PowerSeries.X^2) := by
    have h := (coePowerSeries_dvd_iff _ _).mpr (betaContactRoot_sq_mod hp₂ hL)
    simpa [b, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X] using h
  have hB : B^2 = 1-PowerSeries.X^2 := by
    have h := congrArg (PowerSeries.map (betaOddCoefficientResidue p)) (betaLocalRoot_sq p hp₂)
    simpa [B] using h
  have hcB : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [B, PowerSeries.coeff_zero_eq_constantCoeff_apply, betaLocalRoot_constant]
  have hcb : PowerSeries.constantCoeff b = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      betaContactRoot_constant]
  exact betaRoot_unique_below hp₂ hcB hcb (by rw [hB]; exact dvd_sub_comm.mpr hb)

/-- Exact row contact after multiplying by the degree-p−1 digit
weight. Every coefficient needed by the digit windows is included. -/
theorem betaDigitContact {P : Parameters} {N p r : ℕ} [hp : Fact p.Prime]
    (hp₂ : p ≠ 2) (hH : P.H N < p^2)
    (hg : 2*P.g N < P.n N) (hr : r < P.n N) :
    (X : (ZMod p)[X])^(P.L N) ∣
      betaRowF P N p r - betaToothContactRoot p * betaRowG P N p r := by
  let R := betaOddCoefficientResidue p
  let B := PowerSeries.map R (betaLocalRoot p hp₂)
  let b : PowerSeries (ZMod p) := betaContactRoot p
  let u : (ZMod p)[X] := betaRowG P N p r
  let s := (CatalanMeasure.Parametric.rowP P N r).map (Int.castRingHom (ZMod p))
  let W := oddPrimeWeight p
  have hL : P.L N ≤ 2*(p*p) := by
    have hh : P.L N ≤ P.H N := by unfold Parameters.H Parameters.C; omega
    rw [pow_two] at hH
    omega
  have hrB : PowerSeries.X^(P.L N) ∣ B-b := betaLocalRootReduction_congr hp₂ hL
  have hrC : PowerSeries.X^(P.L N) ∣ PowerSeries.X*(s : PowerSeries _) - B*(u : PowerSeries _) := by
    have h := map_dvd (PowerSeries.map R) (betaLocalContact p hp₂ hg hr)
    simpa [map_sub, map_mul, map_pow, PowerSeries.map_X, betaLocalPoly_residue,
      R, B, s, u, betaRowG] using h
  have hu := dvd_add hrC (dvd_mul_of_dvd_left hrB (u : PowerSeries (ZMod p)))
  have he : (PowerSeries.X*(s : PowerSeries _) - B*(u : PowerSeries _)) +
      (B-b)*(u : PowerSeries _) = PowerSeries.X*(s : PowerSeries _) - b*(u : PowerSeries _) := by ring
  rw [he] at hu
  have hh := (coePowerSeries_dvd_iff ((X * s) - betaContactRoot p*u) _).mp (by
    simpa [b, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X] using hu)
  have hh' := dvd_mul_of_dvd_left hh W
  have hw : W*betaContactRoot p = betaToothContactRoot p := betaContactRoot_tooth
  have e : (X*s-betaContactRoot p*u)*W =
      betaRowF P N p r - betaToothContactRoot p*u := by
    rw [← hw]
    unfold betaRowF
    change (X*s-betaContactRoot p*u)*W = X*s*W - W*betaContactRoot p*u
    ring
  rw [e] at hh'
  exact hh'

end

end CatalanCore.Uniform.Content.Generic.UR
