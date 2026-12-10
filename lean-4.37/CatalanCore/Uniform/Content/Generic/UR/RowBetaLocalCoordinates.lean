module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaLocalContact
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaSaturation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial OAI.InternalCatalan CatalanMeasure.Parametric CatalanMeasure.GenD

noncomputable section

theorem betaSignedS_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (P : Parameters) (N r : ℕ) :
    (betaSignedS R P N r).map f = betaSignedS K P N r := by
  unfold betaSignedS
  rw [← reflect_map, Chebyshev.map_T]

theorem betaSignedU_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (P : Parameters) (N r : ℕ) :
    (betaSignedU R P N r).map f = betaSignedU K P N r := by
  unfold betaSignedU
  rw [← reflect_map, Chebyshev.map_U]

theorem betaFreeRow_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (P : Parameters) (N r : ℕ) (j : BetaFreeIndex P N) :
    f (betaFreeRow P N r j) = betaFreeRow P N r j := by
  cases j with
  | inl i => simpa [betaFreeRow] using congrArg (fun q : K[X] => q.coeff i.val) (betaSignedU_map f P N r)
  | inr i => simpa [betaFreeRow] using congrArg (fun q : K[X] => q.coeff i.val) (betaSignedS_map f P N r)

def betaLocalRootPolynomial (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2) (L : ℕ) :
    (coefficientLocalRing p)[X] :=
  PowerSeries.trunc L (betaLocalRoot p hp₂)

theorem betaLocalSignedContact {P : Parameters} {N p r : ℕ} [Fact p.Prime]
    (hp₂ : p ≠ 2) (hg : 2*P.g N < P.n N) (hr : r < P.n N) :
    (X : (coefficientLocalRing p)[X])^(P.L N) ∣
      X*betaSignedS _ P N r - betaLocalRootPolynomial p hp₂ (P.L N)*betaSignedU _ P N r := by
  let P₀ : Parameters := { P with h0 := 0 }
  have h := betaLocalContact (P := P₀) p hp₂ hg hr
  have hP₀ : P₀.h N = 0 := by simp [P₀, Parameters.h]
  have hs : rowP P₀ N r = betaSignedS ℤ P N r := by
    rw [betaSignedS_rowP P₀ hg hr, hP₀, pow_zero, one_mul]
    rfl
  have hu : rowD P₀ N r = betaSignedU ℤ P N r := by
    rw [betaSignedU_rowD P₀ hg hr, hP₀, pow_zero, one_mul]
    rfl
  rw [hs, hu] at h
  let S := betaSignedS (coefficientLocalRing p) P N r
  let U := betaSignedU (coefficientLocalRing p) P N r
  let B := betaLocalRoot p hp₂
  let b := betaLocalRootPolynomial p hp₂ (P.L N)
  have ht : (PowerSeries.X : PowerSeries (coefficientLocalRing p))^(P.L N) ∣
      B - (b : PowerSeries _) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    simp [b, B, betaLocalRootPolynomial, PowerSeries.coeff_trunc, hi, Polynomial.coeff_coe]
  have hL : P₀.L N = P.L N := rfl
  have H : PowerSeries.X^(P.L N) ∣ (PowerSeries.X*(S : PowerSeries _) - B*(U : PowerSeries _)) := by
    simpa only [betaLocalPoly, betaSignedS_map, betaSignedU_map, S, U, B,hL] using h
  have hadd := dvd_add H (dvd_mul_of_dvd_left ht (U : PowerSeries (coefficientLocalRing p)))
  have e : (PowerSeries.X*(S : PowerSeries _) - B*(U : PowerSeries _)) +
      (B-(b : PowerSeries _))*(U : PowerSeries _) = PowerSeries.X*(S : PowerSeries _) -
        (b : PowerSeries _)*(U : PowerSeries _) := by ring
  have he' : ((X*S-b*U : (coefficientLocalRing p)[X]) : PowerSeries (coefficientLocalRing p)) = PowerSeries.X*(S : PowerSeries _) -
      (b : PowerSeries _)*(U : PowerSeries _) := by simp
  rw [e, ← he', PowerSeries.X_pow_dvd_iff] at hadd
  rw [Polynomial.X_pow_dvd_iff]
  exact fun i hi => by simpa only [Polynomial.coeff_coe] using hadd i hi

/-- Rows of the change-of-basis matrix are the coefficients of the
actual signed Chebyshev rows in the saturated free-coordinate basis. -/
def betaOddFreeMatrix (P : Parameters) (N p : ℕ) [Fact p.Prime]
    (e : Fin (P.n N) ≃ BetaFreeIndex P N) :
    Matrix (Fin (P.n N)) (Fin (P.n N)) (coefficientLocalRing p) :=
  Matrix.of fun r j => betaFreeRow P N r (e j)

theorem betaOddFreeMatrix_unit (P : Parameters) (N : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hp₂ : p ≠ 2) (hg : 2*P.g N < P.n N)
    (e : Fin (P.n N) ≃ BetaFreeIndex P N) :
    ((betaOddFreeMatrix P N p e).map (betaOddCoefficientResidue p)).det ≠ 0 := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp₂ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.out.ne_one)
  letI : NeZero (2 : ZMod p) := ⟨htwo⟩
  let φ := (betaLocalRootPolynomial p hp₂ (P.L N)).map (betaOddCoefficientResidue p)
  have hc (r : Fin (P.n N)) : X^(P.L N) ∣
      X*betaSignedS (ZMod p) P N r - φ*betaSignedU (ZMod p) P N r := by
    have h := map_dvd (Polynomial.mapRingHom (betaOddCoefficientResidue p))
      (betaLocalSignedContact hp₂ hg r.isLt)
    simpa [φ, betaSignedS_map, betaSignedU_map] using h
  let T := (betaOddFreeMatrix P N p e).map (betaOddCoefficientResidue p)
  have hsurj := (betaFreeRowMap_bijective P N hg φ hc).2
  have hex (i : Fin (P.n N)) :
      ∃ c : Fin (P.n N) → ZMod p, ∀ j, (∑ r, c r * T r j) = (1 : Matrix _ _ _) i j := by
    obtain ⟨c, hc⟩ := hsurj (fun k => (1 : Matrix (Fin (P.n N)) (Fin (P.n N)) (ZMod p)) i (e.symm k))
    refine ⟨c, fun j => ?_⟩
    have hj := congrFun hc (e j)
    change _ = (1 : Matrix (Fin (P.n N)) (Fin (P.n N)) (ZMod p)) i (e.symm (e j)) at hj
    rw [e.symm_apply_apply] at hj
    simpa [T, betaOddFreeMatrix, betaFreeRowMap, betaFreeRow_map] using hj
  choose c hc' using hex
  let M : Matrix (Fin (P.n N)) (Fin (P.n N)) (ZMod p) := Matrix.of c
  have hm : M*T = 1 := by
    ext i j
    simpa [M, Matrix.mul_apply] using hc' i j
  exact Matrix.det_ne_zero_of_left_inverse hm

end

end CatalanCore.Uniform.Content.Generic.UR
