module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussLocal
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFinite
public import CatalanCore.Linalg.RankDvd

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric CatalanMeasure.GenD
open GaussField Polynomial Matrix OAI.InternalCatalan

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

/-- The leading residue and the formal Catalan companion are kept
in the polynomial ring over the local coefficient ring. -/
private def betaGaussDigitLift (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2) :
    Matrix (Fin ((betaParametersAt S N).n 1)) (Fin ((betaParametersAt S N).n 1))
      (coefficientLocalRing p)[X] :=
  let P := betaParametersAt S N
  Matrix.of fun i j =>
    C ⟨(p : ℚ)^2*filteredEntryRat P 0 1 i.val j.val,scaled_base_den P hp₂ hH i j⟩ +
      C (p : coefficientLocalRing p)^2 * X *
        C ⟨filteredCatalanCoeffRat P 1 i.val j.val,catalan_matrix_den P hp₂ i j⟩

private theorem betaGaussDigitLift_map (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2) :
    (betaGaussDigitLift S N hp₂ hH).map (betaLocalGaussEval p) =
      (betaGaussRat p (p : ℚ))^2 • betaRawGaussMatrix p S N := by
  ext i j
  simp only [betaGaussDigitLift,Matrix.map_apply,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,map_mul,map_add,map_pow,betaLocalGaussEval_C,betaLocalGaussEval_X,
    betaRawGaussMatrix,CatalanMeasure.Parametric.measureBaseMatrix,
    CatalanMeasure.Parametric.measureCatalanMatrix,Matrix.add_apply]
  rw [show ((p : coefficientLocalRing p).val) = (p : ℚ) from rfl]
  ring

private theorem betaGaussDigitLift_red (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2) :
    (betaGaussDigitLift S N hp₂ hH).map (betaLocalPolynomialResidue p) =
      (scaledResidueMatrix (p := p) (betaRawMatrix S N 0)).map (betaLocalConstantResidue p) := by
  ext i j
  let R := coefficientLocalRing p
  have hzero : betaLocalPolynomialResidue p (C (p : R)) = 0 := by
    simp [betaLocalPolynomialResidue,betaLocalPrime_residue]
  simp only [betaGaussDigitLift,Matrix.map_apply,Matrix.of_apply,map_add,map_mul,map_pow,hzero,
    zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,add_zero,scaledResidueMatrix,betaRawMatrix]
  simp [betaLocalPolynomialResidue,betaLocalConstantResidue,betaOddCoefficientResidue]

/-- On the formal pencil the same first digit gives the same
determinant lower bound. The indeterminate vanishes from the
normalized digit because its coefficient carries two powers of p. -/
theorem betaRawGaussMatrix_digit (S : BetaScheme) (N : ℕ) (hp₂ : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p^2) :
    let n := (betaParametersAt S N).n 1
    ((((n-betaFiniteRank S N p : ℕ) : ℤ) - 2*(n : ℤ) : ℤ) : WithTop ℤ) ≤
      gaussVal p Unit (betaRawGaussMatrix p S N).det := by
  let n := (betaParametersAt S N).n 1
  let M := betaGaussDigitLift S N hp₂ hH
  let R := scaledResidueMatrix (p := p) (betaRawMatrix S N 0)
  let r := R.rank
  let q := betaGaussRat p (p : ℚ)
  let c := betaLocalGaussEval p
  let e := n-r
  obtain ⟨A,B,hAB⟩ := matrix_rank_factorization R
  have hR : (R.map (betaLocalConstantResidue p)).rank ≤ r := by
    rw [← hAB,Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  have hM : (M.map (betaLocalPolynomialResidue p)).rank + e ≤ n := by
    rw [betaGaussDigitLift_red]
    have hr : r ≤ n := Matrix.rank_le_width R
    change (R.map (betaLocalConstantResidue p)).rank + (n-r) ≤ n
    refine (Nat.add_le_add_right hR _).trans_eq ?_
    rw [add_comm r,Nat.sub_add_cancel hr]
  obtain ⟨F,hF⟩ := CatalanCore.Linalg.dvd_det_of_rank (betaLocalPolynomialResidue p)
    (Polynomial.prime_C_iff.mpr (betaLocalPrime_prime p)) (betaLocalPolynomial_ker p) n e M hM
  have hv : (e : WithTop ℤ) ≤ gaussVal p Unit (M.map c).det := by
    change _ ≤ gaussVal p Unit (c.mapMatrix M).det
    rw [← RingHom.map_det,hF,map_mul,map_pow,AddValuation.map_mul,AddValuation.map_pow]
    rw [show gaussVal p Unit (c (C (p : coefficientLocalRing p))) = 1 from betaLocalGaussEval_prime p]
    simpa only [nsmul_one,add_zero] using
      add_le_add (le_refl (e : WithTop ℤ)) (betaLocalGaussEval_nonneg p F)
  have hq : gaussVal p Unit q = 1 := by
    have h := betaLocalGaussEval_prime p
    rw [betaLocalGaussEval_C] at h
    exact h
  rw [betaGaussDigitLift_map,Matrix.det_smul,Fintype.card_fin,AddValuation.map_mul,
    AddValuation.map_pow,AddValuation.map_pow,hq] at hv
  let d : ℤ := 2*(n : ℤ)
  have hd : n • (2 • (1 : WithTop ℤ)) = (d : WithTop ℤ) := by
    change n • (2 • ((1 : ℤ) : WithTop ℤ)) = (d : WithTop ℤ)
    rw [← WithTop.coe_nsmul,← WithTop.coe_nsmul,WithTop.coe_inj]
    simp [d,mul_comm]
  rw [hd] at hv
  have hh := add_le_add (le_refl ((-d : ℤ) : WithTop ℤ)) hv
  rw [← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at hh
  change (((e : ℤ)-d : ℤ) : WithTop ℤ) ≤ _
  simpa only [sub_eq_add_neg,add_comm,WithTop.coe_add,WithTop.coe_natCast] using hh

end

end CatalanCore.Uniform.Content.Generic.UR
