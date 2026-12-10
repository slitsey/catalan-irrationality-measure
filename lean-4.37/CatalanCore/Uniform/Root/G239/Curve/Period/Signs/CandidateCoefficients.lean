module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.FamilyCandidate
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.Defs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric RateIntegrals Arithmetic

theorem family_candidate_coefficients (t : NodeParameter) (delta : ℤ) (coords : List ℤ) (direction : ℤ)
    (hparam : t.val=((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (direction : ℝ)*(delta : ℝ)/(nodeListScale : ℝ))
    (hfirst : coords.getD 0 0=nodeListCentre[0]!+direction*delta)
    (hcheck : candidateCheck nodeListScale delta nodeListCentre
      affineFamilySlopeIntegers coords direction 10000000000000000=true) :
    (familyData t).v 0=(coefficientCandidate CatalanCore.GNV.g239 nodeListScale.toNat coords).v 0 ∧
    ∀ i : Fin 4, i≠0 → |(familyData t).v i-
      (coefficientCandidate CatalanCore.GNV.g239 nodeListScale.toNat coords).v i|≤101/1000000000000000 := by
  have hs : ((nodeListScale.toNat : ℕ) : ℝ)=(nodeListScale : ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg nodeScale_pos.le]
  constructor
  · change t.val=(coords.getD 0 0 : ℝ)/(nodeListScale.toNat : ℝ)
    rw [hparam,hfirst,hs]
    push_cast
    ring
  · intro i hi
    have hh (j : Fin 3) := family_candidate_tail t delta coords direction hparam hcheck j
    fin_cases i
    · exact False.elim (hi rfl)
    · exact (hh 0).trans (by norm_num)
    · exact (hh 1).trans (by norm_num)
    · exact (hh 2).trans (by norm_num)

theorem parameter_left_eq : nodeParameterLeft.val=
    ((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (-1 : ℝ)*(nodeListDelta : ℝ)/(nodeListScale : ℝ) := by
  simp only [nodeParameterLeft,nodeParameterLo,Rat.cast_div,Rat.cast_intCast,Rat.cast_sub,Int.cast_sub]
  ring

theorem parameter_right_eq : nodeParameterRight.val=
    ((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (1 : ℝ)*(nodeListDelta : ℝ)/(nodeListScale : ℝ) := by
  simp only [nodeParameterRight,nodeParameterHi,Rat.cast_div,Rat.cast_intCast,Rat.cast_add,Int.cast_add]
  ring
#print axioms family_candidate_coefficients
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
