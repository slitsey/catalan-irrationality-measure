module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDescriptor
public import CatalanMeasure.Parametric.RawDigitReduction
public import CatalanMeasure.Parametric.ResidueRank

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset OAI.InternalCatalan CatalanMeasure.Parametric CatalanCore.Uniform.Content.Generic.HOL

/-- The normalized entry on an unfiltered column. Both blocks use
the first digit of their original kernel and the prescribed companion. -/
noncomputable def betaToothDigit (P : Parameters) (p r j : ℕ) [Fact p.Prime] : ZMod p :=
  (∑ i ∈ range (P.H 1), ((rowP P 1 r).coeff i : ZMod p) *
    (oddPrimeWeight p).coeff (oddPrimeDigitRemainder p i j) *
      palindromicRatResidue p (momentRatSigned (oddPrimeDigitRow p i j) (j / p))) -
    (3 / 2 : ZMod p) * ∑ i ∈ range (P.H 1), ((rowD P 1 r).coeff i : ZMod p) *
      (if i % p = j % p then palindromicRatResidue p (zetaRat (i / p) (j / p)) else 0)

/-- A normalized filtered entry uses the complete column difference.
This definition applies when `q` has an arbitrary least digit. -/
noncomputable def betaDigitMatrix (S : BetaScheme) (N p : ℕ) [Fact p.Prime] :
    Matrix (Fin ((betaParametersAt S N).n 1)) (Fin ((betaParametersAt S N).n 1)) (ZMod p) :=
  let P := betaParametersAt S N
  Matrix.of fun r k => ∑ v ∈ range (P.q 1 + 1),
    ((-1 : ZMod p) ^ v * ((P.q 1).choose v : ZMod p)) * betaToothDigit P p r (P.b 1 + k + v)

theorem betaDigitMatrix_eq (S : BetaScheme) (N : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hH : (betaParametersAt S N).H 1 < p ^ 2) :
    scaledResidueMatrix (p := p) (betaRawMatrix S N 0) = betaDigitMatrix S N p := by
  let P := betaParametersAt S N
  ext r k
  change palindromicRatResidue p ((p : ℚ) ^ 2 * filteredEntryRat P 0 1 r k) = _
  let Q (v : ℕ) := (p : ℚ) ^ 2 * rawEntryRat P 0 1 r (P.b 1 + k + v)
  have hj (v : ℕ) (hv : v ∈ range (P.q 1 + 1)) : P.b 1 + k.val + v < P.H 1 := by
    have hk : k.val < P.n 1 := k.isLt
    have hv' := mem_range.mp hv
    simp only [Parameters.H, Parameters.C, Parameters.L]
    omega
  have hQ (v : ℕ) (hv : v ∈ range (P.q 1 + 1)) :
      ((Q v).den : ZMod p) ≠ 0 ∧
        palindromicRatResidue p (Q v) = betaToothDigit P p r (P.b 1 + k + v) :=
    raw_zero_digit_reduction P hp hH (hj v hv)
  have hterm (v : ℕ) (hv : v ∈ range (P.q 1 + 1)) :
      ((filterCoeffRat P 1 v * Q v).den : ZMod p) ≠ 0 ∧
      palindromicRatResidue p (filterCoeffRat P 1 v * Q v) =
        palindromicRatResidue p (filterCoeffRat P 1 v) * palindromicRatResidue p (Q v) :=
    rational_residue_mul (filterCoeff_den P 1 v) (hQ v hv).1
  have hscale : (p : ℚ) ^ 2 * filteredEntryRat P 0 1 r k =
      ∑ v ∈ range (P.q 1 + 1), filterCoeffRat P 1 v * Q v := by
    rw [CatalanMeasure.Parametric.filteredEntryRat, mul_sum]
    apply sum_congr rfl
    intro v _
    unfold Q
    ring
  rw [hscale]
  change _ = ∑ v ∈ range (P.q 1 + 1),
    ((-1 : ZMod p) ^ v * ((P.q 1).choose v : ZMod p)) * betaToothDigit P p r (P.b 1 + k + v)
  calc
    _ = ∑ v ∈ range (P.q 1 + 1), palindromicRatResidue p (filterCoeffRat P 1 v * Q v) :=
      (rational_residue_sum (range (P.q 1 + 1)) _ (fun v hv => (hterm v hv).1)).2
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [(hterm v hv).2, filterCoeff_residue, (hQ v hv).2]

/-- In the degree-`p-1` weight, exactly one coefficient can send a
fixed row monomial to the prescribed column tooth. -/
theorem betaDigitWeight_residue {p i j r : ℕ} (hp : 0 < p) (hr : r < p) :
    (i + 1 + r) % p = j % p ↔ r = oddPrimeDigitRemainder p i j := by
  let R := oddPrimeDigitRemainder p i j
  have hR : R < p := oddPrimeDigitRemainder_lt hp
  have hd₀ := oddPrimeDigitRow_numerator_dvd (i := i) (j := j) hp
  have hmod {s : ℕ} (hd : (p : ℤ) ∣ (i : ℤ) + 1 + (s : ℤ) - (j % p : ℕ)) :
      (i + 1 + s) % p = j % p := by
    have he : (((i : ℤ) + 1 + s) : ℤ) ≡ ((j % p : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using dvd_neg.mpr hd)
    unfold Int.ModEq at he
    have hjp : ((j % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt j hp
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hjp] at he
    exact_mod_cast he
  constructor
  · intro h
    have hI : ((j % p : ℕ) : ℤ) ≡ ((i : ℤ) + 1 + r) [ZMOD (p : ℤ)] := by
      show ((j % p : ℕ) : ℤ) % (p : ℤ) = ((i : ℤ) + 1 + r) % (p : ℤ)
      exact_mod_cast (show (j % p) % p = (i + 1 + r) % p by simpa using h.symm)
    have hd := dvd_sub hI.dvd hd₀
    have hdiff : (p : ℤ) ∣ (r : ℤ) - (R : ℤ) := by convert hd using 1 <;> ring
    have hh : ((R : ℤ) : ℤ) ≡ (r : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hdiff
    unfold Int.ModEq at hh
    have hRz : (R : ℤ) < (p : ℤ) := by exact_mod_cast hR
    have hrz : (r : ℤ) < (p : ℤ) := by exact_mod_cast hr
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hRz,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) hrz] at hh
    exact_mod_cast hh.symm
  · rintro rfl
    exact hmod hd₀

theorem betaDigitWeight_quotient {p i j : ℕ} (hp : 0 < p) :
    (((i + 1 + oddPrimeDigitRemainder p i j) / p : ℕ) : ℤ) - 1 = oddPrimeDigitRow p i j := by
  let r := oddPrimeDigitRemainder p i j
  let n := i + 1 + r
  have hm : n % p = j % p := (betaDigitWeight_residue hp (oddPrimeDigitRemainder_lt hp)).mpr rfl
  have hn : (n : ℤ) = ((j % p : ℕ) : ℤ) + (p : ℤ) * (n / p : ℕ) := by
    exact_mod_cast (show n = j % p + p * (n / p) by rw [← hm]; exact (Nat.mod_add_div n p).symm)
  have hd : (i : ℤ) + 1 + (r : ℤ) - (j % p : ℕ) = (p : ℤ) * (n / p : ℕ) := by
    rw [← show (n : ℤ) = (i : ℤ) + 1 + r by exact_mod_cast rfl, hn]
    ring
  change ((n / p : ℕ) : ℤ) - 1 = _
  unfold oddPrimeDigitRow
  change _ = ((i : ℤ) + 1 + (r : ℤ) - (j % p : ℕ)) / (p : ℤ) - 1
  rw [hd, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne')]

end CatalanCore.Uniform.Content.Generic.UR
