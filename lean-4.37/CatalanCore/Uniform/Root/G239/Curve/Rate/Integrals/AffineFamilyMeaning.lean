module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyCheck
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineListsSound
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.NodeResidual

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open AffinePolynomial
open CatalanCore.Uniform.Decay.CurveSign

noncomputable def affineFamilySlope (i : Fin 9) : ℝ :=
  ((affineFamilySlopeIntegers[i.val]! : ℤ) : ℝ)/(nodeListScale : ℝ)

noncomputable def affineFamilyPredictor (t : NodeParameter) (i : Fin 9) : ℝ :=
  nodeIntegerCertificate.realCentre i+affineFamilySlope i*(t.val-(nodeParameterMiddle : ℝ))

noncomputable def affineFamilyParameter (t : NodeParameter) : ℝ :=
  (t.val-(nodeParameterMiddle : ℝ))*(nodeListScale : ℝ)/(nodeListDelta : ℝ)

theorem affineFamilyCheck_spec :
    0<nodeListScale ∧ 0<nodeListDelta ∧
      (∀ l∈affineFamilySlopeIntegers,l.natAbs≤5*nodeListScale.natAbs) ∧
      (∀ row∈nodeListPreconditioner,row.length=9) ∧
      (∀ p∈nodeRawEquations,∀ t∈p,t.2.length=10 ∧ t.2.sum≤11) ∧
      (∀ p∈affineResiduals nodeListScale nodeListDelta nodeListCentre affineFamilySlopeIntegers
        11 nodeRawEquations nodeListPreconditioner,
          (mass p : ℤ)*10000000000000*10≤9*nodeListScale^23) := by
  have hc := affineFamily_checked
  simp only [affineFamilyCheck,affineResidualCheck,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨h0,hm⟩,hs⟩,hv⟩,hr⟩ := hc
  exact ⟨h0.1,h0.2.1,hs,hm,hv,hr⟩

theorem affineFamilyParameter_bound (t : NodeParameter) : |affineFamilyParameter t|≤1 := by
  have hs : (0 : ℝ)<(nodeListScale : ℝ) := by exact_mod_cast affineFamilyCheck_spec.1
  have hd : (0 : ℝ)<(nodeListDelta : ℝ) := by exact_mod_cast affineFamilyCheck_spec.2.1
  have ht := nodeParameter_deviation t.val t.property
  rw [affineFamilyParameter,abs_div,abs_mul,abs_of_pos hs,abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  have hh := (le_div_iff₀ hs).mp ht
  simpa using hh

theorem affineFamilySlope_bound (i : Fin 9) : |affineFamilySlope i|≤5 := by
  have hs : (0 : ℝ)<(nodeListScale : ℝ) := by exact_mod_cast affineFamilyCheck_spec.1
  have hi : i.val<affineFamilySlopeIntegers.length := by change i.val<9; exact i.isLt
  have hm : affineFamilySlopeIntegers[i.val]!∈affineFamilySlopeIntegers := by
    simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have hb := affineFamilyCheck_spec.2.2.1 _ hm
  have hbr : |((affineFamilySlopeIntegers[i.val]! : ℤ) : ℝ)|≤5*(nodeListScale : ℝ) := by
    have hh : ((affineFamilySlopeIntegers[i.val]! : ℤ).natAbs : ℝ)≤5*(nodeListScale.natAbs : ℝ) := by exact_mod_cast hb
    simpa only [Nat.cast_natAbs,Int.cast_abs,abs_of_pos hs] using hh
  rw [affineFamilySlope,abs_div,abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr hbr

theorem affineFamilyPredictor_mem (t : NodeParameter) : affineFamilyPredictor t∈nodeIntegerCertificate.carrier := by
  intro i
  rw [affineFamilyPredictor,add_sub_cancel_left,abs_mul]
  have hs : (0 : ℝ)<(nodeListScale : ℝ) := by exact_mod_cast affineFamilyCheck_spec.1
  have hd : (0 : ℝ)<(nodeListDelta : ℝ) := by exact_mod_cast affineFamilyCheck_spec.2.1
  have hh := mul_le_mul (affineFamilySlope_bound i) (nodeParameter_deviation t.val t.property)
    (abs_nonneg _) (by norm_num : (0 : ℝ)≤5)
  simpa only [nodeIntegerCertificate,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast,
    Nat.cast_ofNat,mul_div_assoc] using hh

#print axioms affineFamilyPredictor_mem
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
