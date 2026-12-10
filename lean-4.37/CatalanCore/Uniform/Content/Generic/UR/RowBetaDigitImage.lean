module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDigitContact
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaLocalCoordinates
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaWeightedImage

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset OAI.InternalCatalan CatalanMeasure.Parametric CatalanMeasure.GenD

noncomputable section

private theorem betaDigitSignedContact {P : Parameters} {N p r : ℕ} [Fact p.Prime]
    (hp₂ : p ≠ 2) (hH : P.H N < p^2) (hg : 2*P.g N < P.n N) (hr : r < P.n N) :
    (X : (ZMod p)[X])^(P.L N) ∣
      X*betaSignedS _ P N r - betaContactRoot p*betaSignedU _ P N r := by
  let R := betaOddCoefficientResidue p
  let f := betaContactRoot p
  let φ := (betaLocalRootPolynomial p hp₂ (P.L N)).map R
  let S := betaSignedS (ZMod p) P N r
  let U := betaSignedU (ZMod p) P N r
  have hL : P.L N ≤ 2*(p*p) := by
    have hh : P.L N ≤ P.H N := by unfold Parameters.H Parameters.C; omega
    rw [pow_two] at hH
    omega
  have h₁ : X^(P.L N) ∣ X*S - φ*U := by
    have h := map_dvd (Polynomial.mapRingHom R) (betaLocalSignedContact hp₂ hg hr)
    simpa [φ,S,U,betaSignedS_map,betaSignedU_map] using h
  have h₂ : X^(P.L N) ∣ φ-f := by
    rw [Polynomial.X_pow_dvd_iff]
    have h := (PowerSeries.X_pow_dvd_iff.mp (betaLocalRootReduction_congr hp₂ hL))
    intro i hi
    simpa [φ, f, R, betaLocalRootPolynomial, PowerSeries.coeff_trunc, hi, Polynomial.coeff_coe]
      using h i hi
  have h := dvd_add h₁ (dvd_mul_of_dvd_left h₂ U)
  have he : (X*S-φ*U)+(φ-f)*U = X*S-f*U := by ring
  rwa [he] at h

private theorem betaOneSubX_pow_degree {K : Type*} [Field K] (s n : ℕ) (hs : 0 < s) :
    ((1-X^s : K[X])^n).natDegree = n*s := by
  rw [natDegree_pow]
  congr 1
  rw [← natDegree_neg, neg_sub, ← C_1, natDegree_X_pow_sub_C]

private theorem betaDigitBaseFactors (P : Parameters) {p N : ℕ} [hp : Fact p.Prime]
    (hp₂ : p ≠ 2) :
    let D := (1-X : (ZMod p)[X])^(P.h N)
    let W := oddPrimeWeight p
    D.coeff 0 ≠ 0 ∧ W.coeff 0 ≠ 0 ∧ D.natDegree = P.h N ∧ W.natDegree = p-1 := by
  have hodd := hp.out.mod_two_eq_one_iff_ne_two.mpr hp₂
  refine ⟨by simp [coeff_zero_eq_eval_zero], by simp [oddPrimeWeight,coeff_zero_eq_eval_zero], ?_, ?_⟩
  · simpa using betaOneSubX_pow_degree (K := ZMod p) 1 (P.h N) (by decide)
  · rw [oddPrimeWeight,betaOneSubX_pow_degree _ _ (by decide)]
    omega

/-- The finite digit image from G-LOWRANGE Lemma 1, on the actual
row polynomials used to read the first digit. -/
theorem betaDigitRow_image (P : Parameters) (N : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hp₂ : p ≠ 2) (hH : P.H N < p^2) (hg : 2*P.g N < P.n N) (F G : (ZMod p)[X]) :
    (∃ c : Fin (P.n N) → ZMod p,
      F = ∑ r, C (c r) * betaRowF P N p r ∧
      G = ∑ r, C (c r) * betaRowG P N p r) ↔
      (∀ j ∉ Finset.Ico (P.A N+1) (P.H N+p), F.coeff j = 0) ∧
      (∀ j ∉ Finset.Ico (P.A N+1) (P.H N), G.coeff j = 0) ∧
      ((1-X)^(P.h N)*oddPrimeWeight p ∣ F) ∧
      ((1-X)^(P.h N) ∣ G) ∧
      X^(P.L N) ∣ F-betaToothContactRoot p*G := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp₂ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.out.ne_one)
  letI : NeZero (2 : ZMod p) := ⟨htwo⟩
  let D := (1-X : (ZMod p)[X])^(P.h N)
  let W := oddPrimeWeight p
  obtain ⟨hD,hW,hdD,hdW⟩ := betaDigitBaseFactors P (N := N) hp₂
  have hw : X^(P.L N) ∣ W * betaContactRoot p - betaToothContactRoot p := by
    rw [show W * betaContactRoot p = betaToothContactRoot p from betaContactRoot_tooth, sub_self]
    exact dvd_zero _
  have hh := betaWeightedImage P N (p-1) hg (betaContactRoot p) W D (betaToothContactRoot p)
    hW hD hdW hdD hw (fun r => betaDigitSignedContact hp₂ hH hg r.isLt) F G
  have hH' : P.H N+1+(p-1) = P.H N+p := by have := hp.out.pos; omega
  rw [hH'] at hh
  have hF (c : Fin (P.n N) → ZMod p) :
      ∑ r, C (c r) * betaRowF P N p r = X*(D*W)*betaSignedSumS P N c := by
    simp only [betaSignedSumS, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [betaRowF, betaSignedS_rowP P hg r.isLt, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, (betaSignedRows_integerMap P N r).1]
    change _ * (X*(D*betaSignedS _ P N r)*W) = _
    ring
  have hG (c : Fin (P.n N) → ZMod p) :
      ∑ r, C (c r) * betaRowG P N p r = D*betaSignedSumU P N c := by
    simp only [betaSignedSumU, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [betaRowG, betaSignedU_rowD P hg r.isLt, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, (betaSignedRows_integerMap P N r).2]
    change _ * (D*betaSignedU _ P N r) = _
    ring
  simpa only [hF,hG,D,W] using hh

end

end CatalanCore.Uniform.Content.Generic.UR
