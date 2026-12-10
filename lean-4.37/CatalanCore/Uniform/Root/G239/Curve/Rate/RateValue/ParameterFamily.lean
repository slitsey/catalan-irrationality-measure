module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyEnclosure
public import CatalanCore.Uniform.Root.G239.Curve.Loop.DataBindings
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ConstantParts

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.CurveSign

noncomputable def rateFamilyCoordinates (t : NodeParameter) : Fin 4 → ℝ :=
  ![affineFamilyParameter t,
    (nodeFamily t 0-nodeIntegerCertificate.realCentre 0-affineFamilySlope 0*(t.val-nodeParameterMiddle))*10000000000000,
    (nodeFamily t 1-nodeIntegerCertificate.realCentre 1-affineFamilySlope 1*(t.val-nodeParameterMiddle))*10000000000000,
    (nodeFamily t 2-nodeIntegerCertificate.realCentre 2-affineFamilySlope 2*(t.val-nodeParameterMiddle))*10000000000000]

 theorem rateFamilyCoordinates_bound (t : NodeParameter) (i : Fin 4) :
    |rateFamilyCoordinates t i|≤1 := by
  fin_cases i
  · exact affineFamilyParameter_bound t
  all_goals
    norm_num [rateFamilyCoordinates,abs_mul]
  · nlinarith [family_affine_enclosure t 0]
  · nlinarith [family_affine_enclosure t 1]
  · nlinarith [family_affine_enclosure t 2]

 theorem rateParameterFunction_family (t : NodeParameter) (j : Fin 4) (z : ℂ) :
    rateParameterFunction j (rateFamilyCoordinates t) z=((familyData t).v j:ℂ) := by
  have hS : (nodeListScale:ℝ)≠0 := by exact_mod_cast (ne_of_gt nodeScale_pos)
  have hD : (nodeListDelta:ℝ)≠0 := by exact_mod_cast (ne_of_gt nodeDelta_pos)
  have hSC : (unitScale:ℂ)≠0 := by exact_mod_cast (ne_of_gt unitScale_pos)
  have hDC : (nodeListDelta:ℂ)≠0 := by exact_mod_cast (ne_of_gt nodeDelta_pos)
  have hc1 : Fin.cases t.val (nodeFamily t) (1:Fin 10)=nodeFamily t 0 := rfl
  have hc2 : Fin.cases t.val (nodeFamily t) (2:Fin 10)=nodeFamily t 1 := rfl
  have hc3 : Fin.cases t.val (nodeFamily t) (3:Fin 10)=nodeFamily t 2 := rfl
  fin_cases j
  all_goals
    simp [rateParameterFunction,rateParameterRadius,rateFamilyCoordinates,
      constantValue_components,Powers.value,unitBases,unitCentre_node,
      ← unitScale_node,affineFamilyParameter,affineFamilySlope,
      nodeIntegerCertificate,KrawczykCert.realCentre,nodeParameterMiddle,
      familyData,dataOfCoordinates,Fin.cons,hc1,hc2,hc3] 
    push_cast
    field_simp [hS,hD,hSC,hDC]
    <;> ring

#print axioms rateFamilyCoordinates_bound
#print axioms rateParameterFunction_family
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

