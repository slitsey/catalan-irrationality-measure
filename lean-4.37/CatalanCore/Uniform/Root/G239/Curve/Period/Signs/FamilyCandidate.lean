module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateSound
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyEnclosure

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.CurveSign
open RateIntegrals Arithmetic

noncomputable def coefficientCandidate (P : Parameters) (scale : ℕ) (coords : List ℤ) : AlgebraicData P where
  v := fun i => (coords.getD i.val 0 : ℝ)/(scale : ℝ)
  ca := 0
  ya := 0
  w := 0
  yw := 0

theorem integer_getD_zero (xs : List ℤ) (i : ℕ) : xs.getD i 0 = xs[i]! := by
  rw [List.getD_eq_getElem?_getD,List.getElem!_eq_getElem?_getD]
  rfl

/-- The existing affine family theorem plus a three-scalar comparison encloses the physical coefficients. -/
theorem family_candidate_tail (t : NodeParameter) (delta : ℤ) (coords : List ℤ) (direction : ℤ)
    (hparam : t.val = ((nodeListCentre[0]! : ℤ) : ℝ)/(nodeListScale : ℝ)+
      (direction : ℝ)*(delta : ℝ)/(nodeListScale : ℝ))
    (hcheck : candidateCheck nodeListScale delta nodeListCentre
      affineFamilySlopeIntegers coords direction 10000000000000000 = true)
    (j : Fin 3) :
    |(familyData t).v j.succ-
      (coefficientCandidate CatalanCore.GNV.g239 nodeListScale.toNat coords).v j.succ| ≤
      1/10000000000000+1/10000000000000000 := by
  let k : Fin 9 := ⟨j.val,by omega⟩
  have hf : (familyData t).v j.succ = nodeFamily t k := by fin_cases j <;> rfl
  have hs : (0 : ℝ) < (nodeListScale : ℝ) := by exact_mod_cast nodeScale_pos
  have hscale : ((nodeListScale.toNat : ℕ) : ℝ) = (nodeListScale : ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg nodeScale_pos.le]
  have hm : t.val-(nodeParameterMiddle : ℝ) =
      (direction : ℝ)*(delta : ℝ)/(nodeListScale : ℝ) := by
    rw [hparam]
    simp only [nodeParameterMiddle,Rat.cast_div,Rat.cast_intCast]
    ring
  have hcentre : nodeIntegerCertificate.realCentre k =
      (nodeListCentre.getD (j.val+1) 0 : ℝ)/(nodeListScale : ℝ) := by
    simp only [KrawczykCert.realCentre,nodeIntegerCertificate,Rat.cast_div,Rat.cast_intCast]
    rw [integer_getD_zero]
  have hq := candidateCheck_sound nodeListScale delta nodeListCentre
    affineFamilySlopeIntegers coords direction 10000000000000000 hcheck j.isLt
  have hqp : |(coefficientCandidate CatalanCore.GNV.g239 nodeListScale.toNat coords).v j.succ-
      affineFamilyPredictor t k| ≤ 1/10000000000000000 := by
    simpa only [coefficientCandidate,Fin.val_succ,hscale,affineFamilyPredictor,hcentre,
      affineFamilySlope,hm,integer_getD_zero,k,Nat.cast_ofNat] using hq
  have he := family_affine_enclosure t k
  rw [hf]
  have hId : nodeFamily t k-
      (coefficientCandidate CatalanCore.GNV.g239 nodeListScale.toNat coords).v j.succ =
      (nodeFamily t k-nodeIntegerCertificate.realCentre k-
        affineFamilySlope k*(t.val-(nodeParameterMiddle : ℝ)))+
      (-((coefficientCandidate CatalanCore.GNV.g239 nodeListScale.toNat coords).v j.succ-
        affineFamilyPredictor t k)) := by unfold affineFamilyPredictor; ring
  rw [hId]
  exact (abs_add_le _ _).trans (add_le_add he (by simpa only [abs_neg] using hqp))

#print axioms family_candidate_tail
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
