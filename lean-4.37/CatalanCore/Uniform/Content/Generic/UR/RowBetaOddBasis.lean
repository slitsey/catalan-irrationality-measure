module

public import CatalanMeasure.GenD.Normalizer
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix CatalanMeasure.GenD OAI.InternalCatalan

section

variable (p : ℕ) [Fact p.Prime]

def betaOddCoefficientResidue : coefficientLocalRing p →+* ZMod p where
  toFun x := palindromicRatResidue p x.val
  map_zero' := by simpa using palindromicRatResidue_intCast p 0
  map_one' := by simpa using palindromicRatResidue_intCast p 1
  map_add' x y := palindromicRatResidue_add x.property y.property
  map_mul' x y := palindromicRatResidue_mul x.property y.property

theorem betaOddCoefficient_unitVal (q : coefficientLocalRing p)
    (h : betaOddCoefficientResidue p q ≠ 0) : padicValRat p q.val = 0 := by
  have hd : ¬p ∣ q.val.den := fun h' => q.property ((ZMod.natCast_eq_zero_iff _ _).mpr h')
  have hn : ¬(p : ℤ) ∣ q.val.num := by
    intro h'
    apply h
    have he : (q.val.num : ZMod p) = 0 := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr h'
    change (q.val.num : ZMod p) / (q.val.den : ZMod p) = 0
    rw [he, zero_div]
  rw [padicValRat_def, padicValInt.eq_zero_of_not_dvd hn, multiplicity_eq_zero_of_not_dvd hd]
  simp

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- After a p-unit row basis change the leading residue rank is
unchanged. The matrices here have already been normalized at `p`. -/
theorem betaOddBasis_rank (T A : Matrix I I (coefficientLocalRing p))
    (h : ((T.map (betaOddCoefficientResidue p)).det : ZMod p) ≠ 0) :
    ((T*A).map (betaOddCoefficientResidue p)).rank = (A.map (betaOddCoefficientResidue p)).rank := by
  rw [Matrix.map_mul]
  exact Matrix.rank_mul_eq_right_of_det_ne_zero _ _ h

/-- The determinant valuation is unchanged by the same row basis
change. This includes the vanishing determinant case. -/
theorem betaOddBasis_valuation (T A : Matrix I I (coefficientLocalRing p))
    (h : ((T.map (betaOddCoefficientResidue p)).det : ZMod p) ≠ 0) :
    padicValRat p ((T*A).map (coefficientLocalRing p).subtype).det =
      padicValRat p (A.map (coefficientLocalRing p).subtype).det := by
  have hdet : betaOddCoefficientResidue p T.det ≠ 0 := by
    rwa [RingHom.map_det]
  have hT : ((T.map (coefficientLocalRing p).subtype).det : ℚ) ≠ 0 := by
    change (((coefficientLocalRing p).subtype.mapMatrix T).det : ℚ) ≠ 0
    rw [← RingHom.map_det]
    intro hz
    have he : T.det = 0 := Subtype.ext hz
    exact hdet (by rw [he, map_zero])
  have ht : padicValRat p (T.map (coefficientLocalRing p).subtype).det = 0 := by
    change padicValRat p ((coefficientLocalRing p).subtype.mapMatrix T).det = 0
    rw [← RingHom.map_det]
    exact betaOddCoefficient_unitVal p T.det hdet
  rw [Matrix.map_mul, Matrix.det_mul]
  by_cases ha : (A.map (coefficientLocalRing p).subtype).det = 0
  · rw [ha, mul_zero]
  rw [padicValRat.mul hT ha, ht, zero_add]

end

end CatalanCore.Uniform.Content.Generic.UR
