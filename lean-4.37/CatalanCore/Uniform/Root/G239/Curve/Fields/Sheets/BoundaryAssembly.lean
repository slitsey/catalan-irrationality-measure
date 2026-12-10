module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryMiddlePair
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryOuterSwaps

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_conjugation_all_intervals {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) :
    BoundaryConjugation e y := by
  intro I x hx hx0 k
  fin_cases I
  · exact boundary_conjugation_four_root_intervals h hy 0 (by decide) hx hx0 k
  · exact boundary_outer_interval_swap h hy 1 (Or.inl rfl) hx k
  · exact boundary_conjugation_four_root_intervals h hy 2 (by decide) hx hx0 k
  · exact boundary_zero_interval_swap h hy hx hx0 k
  · exact boundary_middle_interval_swap h hy hx k
  · exact boundary_one_interval_swap h hy hx k
  · exact boundary_conjugation_four_root_intervals h hy 6 (by decide) hx hx0 k
  · exact boundary_outer_interval_swap h hy 7 (Or.inr rfl) hx k
  · exact boundary_conjugation_four_root_intervals h hy 8 (by decide) hx hx0 k

theorem sheet_fields_of_upper_fields {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y) :
    SheetFields P d e (fun k => upperExtension (y k)) :=
  complete_boundary_from_conjugation h hy (boundary_conjugation_all_intervals h hy)

#print axioms boundary_conjugation_all_intervals
#print axioms sheet_fields_of_upper_fields

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
