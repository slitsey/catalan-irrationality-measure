module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.UpperFields
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ZeroEnumeration
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
open CatalanMeasure.Parametric CatalanCore.Uniform.Decay.Machine.RH

/-- The global upper quartet with the three marked residue profiles. -/
theorem exists_marked_upper {P : Parameters} (d : AlgebraicData P) (e : Ends)
    (h : QuarticRegular d e) : ∃ y, UpperFields P d e y := by
  obtain ⟨r,hra,hrq,hri,hInfinity,hZero,hBeta⟩ := Marked.exists_zero_infinity_upper_ordered h
  have hOne := Marked.one_marks_of_zero_infinity h r hra hrq hri hInfinity hZero hBeta
  exact ⟨r,{
    quartic := hrq
    node := h.node_pairing r hra hrq hri hInfinity hZero hOne
    mark_infty := hInfinity
    mark_zero := hZero
    mark_one := hOne
    analytic := hra
    injective := hri }⟩

#print axioms exists_marked_upper
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets