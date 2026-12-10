module
public import CatalanCore.Uniform.Root.G239.Curve.Period
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Distinct
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.HalfIdentification
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Anchors
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Complex
open CatalanCore.Uniform.Decay.Machine.RH
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem selected_marked_enumeration : NodePairing.MarkedEnumeration (familyData selectedParameter) selectedCurve.y := by
  have hy : SheetFields CatalanCore.GNV.g239 (familyData selectedParameter)
      (familyPrepared selectedParameter).ends selectedCurve.y := by
    have hh:=(familyPrepared selectedParameter).sheets
    rw [familyPrepared_data] at hh
    exact hh
  have hr : QuarticRegular (familyData selectedParameter) (familyPrepared selectedParameter).ends := by
    have hh:=(familyPrepared selectedParameter).regular
    rw [familyPrepared_data] at hh
    exact hh
  have hopen : IsOpen {z:ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact ⟨fun k => (hy.y_holo k).analyticOnNhd hopen,hy.quartic,
    fun z hz hw => hy.upper_injective hr hz hw,hy.mark_infty,hy.mark_zero,hy.mark_one⟩

theorem selected_half_chart_identity (H : HalfChartRoots selectedParameter) (i : Fin 3)
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    selectedCurve.y i.castSucc (infinityPath (1/2) (5/4) 1 s)=
      Source.physicalReference i.castSucc (infinityPath (1/2) (5/4) 1 s)+(s:ℂ)^2*H.u i s := by
  have hh:=NodePairing.half_model_eq_marked selectedParameter selectedCurve.y selected_marked_enumeration H i.castSucc s hs
  fin_cases i <;> simpa [halfPhysical,halfReference,Source.physicalReference] using hh

theorem selected_rate_anchors : (-2:ℝ)∈selectedCurve.interval 1 ∧
    (1/2:ℝ)∈selectedCurve.interval 4 ∧ selectedCurve.cb≤(1/2:ℝ) := by
  change (-2:ℝ)∈(familyPrepared selectedParameter).ends.interval 1 ∧
    (1/2:ℝ)∈(familyPrepared selectedParameter).ends.interval 4 ∧
      (familyPrepared selectedParameter).ends.cb≤(1/2:ℝ)
  rw [familyPrepared_ends_endpoint]
  exact ⟨family_left_row_anchor selectedParameter,family_column_anchor selectedParameter,
    family_cb_le_half selectedParameter⟩

theorem selected_affine_position : |affineFamilyParameter selectedParameter|≤1/2 := by
  simpa only [affineFamilyParameter,nodeParameterPosition] using selectedParameter_position

#print axioms selected_marked_enumeration
#print axioms selected_half_chart_identity
#print axioms selected_rate_anchors
#print axioms selected_affine_position
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

