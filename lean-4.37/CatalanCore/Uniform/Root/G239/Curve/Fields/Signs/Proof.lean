module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.NodeSign
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Saturated

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_signs_of_ends {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (he : EndFields P e y) : SignFields P e y where
  row_band := quartic_row_band h hy he
  col_band := quartic_col_band h hy he
  saturated := quartic_saturated h hy he
  gap_left := quartic_gap_left h hy
  gap_one := quartic_gap_one h hy
  gap_right := quartic_gap_right h hy
  col_left := quartic_col_left h hy
  col_right := quartic_col_right h hy

#print axioms quartic_signs_of_ends
end CatalanCore.Uniform.Root.G239.Curve
