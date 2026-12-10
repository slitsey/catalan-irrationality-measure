module

public import CatalanCore.Uniform.Root.G239.Curve.Fields
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.Proof
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.InnerSigns
public import CatalanCore.Uniform.Root.G239.Curve.PeriodSelection
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.Proof

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-! the real period is the right-row constant after the three other
real normalization constants have been fixed in IntegralFields. -/

theorem family_period_continuous : Continuous (fun t : NodeParameter => (familyPrepared t).period) := by
  exact PeriodContinuity.family_period_continuous_proof

theorem family_period_endpoint_signs :
    (familyPrepared nodeParameterLeft).period<0 ∧
    0<(familyPrepared nodeParameterRight).period := by
  exact PeriodSigns.endpoint_signs

theorem exists_period_parameter : ∃ t : NodeParameter,
    (familyPrepared t).period = 0 ∧ |nodeParameterPosition t| ≤ 1/2 := by
  obtain ⟨hl,hr⟩ := family_period_inner_signs
  obtain ⟨t,ht,ha,hb⟩ := exists_family_zero_between
    (fun t : NodeParameter => (familyPrepared t).period) family_period_continuous
    nodeParameterInnerLeft nodeParameterInnerRight nodeParameterInner_order hl.le hr.le
  exact ⟨t,ht,nodeParameterPosition_inner_bound t ha hb⟩

noncomputable def selectedParameter : NodeParameter := Classical.choose exists_period_parameter
theorem selectedParameter_period : (familyPrepared selectedParameter).period=0 :=
  (Classical.choose_spec exists_period_parameter).1

theorem selectedParameter_position : |nodeParameterPosition selectedParameter| ≤ 1/2 :=
  (Classical.choose_spec exists_period_parameter).2

noncomputable def selectedCurve : CatalanCore.Uniform.Decay.Machine.RH.Curve
    CatalanCore.GNV.g239 :=
  curveOfPrepared (familyPrepared selectedParameter) selectedParameter_period

theorem selectedCurve_quartic (k : Fin 4) (z : ℂ) (hz : 0<z.im) :
    (familyData selectedParameter).G (selectedCurve.y k z) z=0 := by
  have h := (familyPrepared selectedParameter).sheets.quartic k z hz
  rw [familyPrepared_data] at h
  exact h

theorem selectedCurve_node :
    selectedCurve.y 0 (familyData selectedParameter).w=(familyData selectedParameter).yw ∧
    selectedCurve.y 3 (familyData selectedParameter).w=(familyData selectedParameter).yw := by
  have h := (familyPrepared selectedParameter).sheets.node
  rw [familyPrepared_data] at h
  exact h

#print axioms exists_period_parameter
#print axioms selectedParameter_position
end CatalanCore.Uniform.Root.G239.Curve

