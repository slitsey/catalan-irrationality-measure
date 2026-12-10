module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaGaussPencil
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddBasis
public import OAI.NumberTheory.Catalan.Arithmetic.OddPrimePairedColumnIntegrality
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open GaussField Polynomial CatalanMeasure.GenD OAI.InternalCatalan

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime]

abbrev BetaLocalResidueField := FractionRing (ZMod p)[X]

def betaLocalConstantResidue : ZMod p →+* BetaLocalResidueField p :=
  (algebraMap (ZMod p)[X] (BetaLocalResidueField p)).comp Polynomial.C

def betaLocalPolynomialResidue : (coefficientLocalRing p)[X] →+* BetaLocalResidueField p :=
  (algebraMap (ZMod p)[X] (BetaLocalResidueField p)).comp
    (Polynomial.mapRingHom (betaOddCoefficientResidue p))

theorem betaLocalPrime_residue :
    betaOddCoefficientResidue p (p : coefficientLocalRing p) = 0 := by
  change palindromicRatResidue p (p : ℚ) = 0
  simp [palindromicRatResidue, Rat.num_natCast, Rat.den_natCast]

theorem betaLocalCoefficient_ker (a : coefficientLocalRing p) :
    betaOddCoefficientResidue p a = 0 ↔ (p : coefficientLocalRing p) ∣ a := by
  constructor
  · intro h
    have hd := rational_div_prime_den_ne_zero_of_residue_zero a.property h
    let b : coefficientLocalRing p := ⟨a.val/(p : ℚ),hd⟩
    refine ⟨b,Subtype.ext ?_⟩
    have hp₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    change a.val = (p : ℚ)*(a.val/(p : ℚ))
    field_simp
  · rintro ⟨b,rfl⟩
    rw [map_mul,betaLocalPrime_residue,zero_mul]

theorem betaLocalPrime_prime : Prime (p : coefficientLocalRing p) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    have he : (p : ℚ) = 0 := congrArg Subtype.val h
    exact hp.out.ne_zero (by exact_mod_cast he)
  · intro h
    have he := h.map (betaOddCoefficientResidue p)
    rw [betaLocalPrime_residue] at he
    exact not_isUnit_zero he
  · intro a b h
    have he := (betaLocalCoefficient_ker p _).mpr h
    rw [map_mul,mul_eq_zero] at he
    exact he.imp ((betaLocalCoefficient_ker p _).mp) ((betaLocalCoefficient_ker p _).mp)

theorem betaLocalPolynomial_ker (f : (coefficientLocalRing p)[X]) :
    betaLocalPolynomialResidue p f = 0 ↔ C (p : coefficientLocalRing p) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  simp only [← betaLocalCoefficient_ker p]
  constructor
  · intro h i
    have he : f.map (betaOddCoefficientResidue p) = 0 := by
      apply IsFractionRing.injective (ZMod p)[X] (BetaLocalResidueField p)
      simpa [betaLocalPolynomialResidue] using h
    simpa only [coeff_map,coeff_zero] using congrArg (fun f : (ZMod p)[X] => f.coeff i) he
  · intro h
    have he : f.map (betaOddCoefficientResidue p) = 0 := by
      ext i
      rw [coeff_map,coeff_zero,h]
    simp [betaLocalPolynomialResidue,he]

def betaLocalGaussEval : (coefficientLocalRing p)[X] →+* GaussK p Unit :=
  eval₂RingHom ((betaGaussRat p).comp (coefficientLocalRing p).subtype) (betaGaussX p)

theorem betaLocalGaussEval_C (a : coefficientLocalRing p) :
    betaLocalGaussEval p (C a) = betaGaussRat p a.val := by
  simp [betaLocalGaussEval]

theorem betaLocalGaussEval_X :
    betaLocalGaussEval p X = betaGaussX p := by
  simp [betaLocalGaussEval]

theorem betaLocalGaussEval_nonneg (f : (coefficientLocalRing p)[X]) :
    0 ≤ gaussVal p Unit (betaLocalGaussEval p f) := by
  nth_rewrite 1 [f.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  apply AddValuation.map_le_sum
  intro i hi
  simp only [map_mul,map_pow,betaLocalGaussEval_C,betaLocalGaussEval_X,
    AddValuation.map_mul,AddValuation.map_pow]
  apply add_nonneg _ (nsmul_nonneg (betaGaussX_nonneg p) _)
  by_cases hz : (f.coeff i).val = 0
  · rw [hz,map_zero,AddValuation.map_zero]
    exact le_top
  · rw [betaGaussRat_valuation p _ hz]
    exact WithTop.coe_nonneg.mpr (rational_valuation_nonneg_of_den_ne_zero (f.coeff i).property)

theorem betaLocalGaussEval_prime :
    gaussVal p Unit (betaLocalGaussEval p (C (p : coefficientLocalRing p))) = 1 := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [betaLocalGaussEval_C,show ((p : coefficientLocalRing p).val) = (p : ℚ) from rfl,
    betaGaussRat_valuation p _ h,padicValRat.self hp.out.one_lt]
  rfl

end

end CatalanCore.Uniform.Content.Generic.UR
