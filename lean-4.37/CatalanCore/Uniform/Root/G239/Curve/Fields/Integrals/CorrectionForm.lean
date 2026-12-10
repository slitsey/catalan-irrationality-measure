module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.RootForm
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Primitive

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric

 theorem HasSquareChart.corrected_off_poles {P : Parameters} {y : Fin 4 → ℂ → ℂ}
    {e : ℝ} (h0 : e ≠ 0) (h1 : e ≠ 1) (k : Fin 4) (hy : HasSquareChart (y k) e) :
    HasSquareChart (correctedSheet P y k) e := by
  have h0c : (e : ℂ) ≠ 0 := by exact_mod_cast h0
  have h1c : (e : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
  have hd0 (a : ℂ) : HasSquareChart (fun z : ℂ => a/z) e :=
    square_chart_analytic (analyticAt_const.div analyticAt_id h0c)
  have hd1 (a : ℂ) : HasSquareChart (fun z : ℂ => a/(z-1)) e :=
    square_chart_analytic (analyticAt_const.div (analyticAt_id.sub analyticAt_const) h1c)
  fin_cases k
  · convert hy.add (((inverse_root_square_chart (P.g0/P.n0 : ℝ) e).sub
      (hd1 (P.h0/P.n0 : ℝ))).add (hd0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]
  · convert hy.add ((((inverse_root_square_chart (P.g0/P.n0 : ℝ) e).neg).sub
      (hd1 (P.h0/P.n0 : ℝ))).add (hd0 ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]
  · convert hy using 1
    funext z
    simp [correctedSheet]
  · convert hy.add ((hd0 (P.b0/P.n0 : ℝ)).add (hd1 (P.q0/P.n0 : ℝ))) using 1
    funext z
    simp [correctedSheet]

#print axioms HasSquareChart.corrected_off_poles
end CatalanCore.Uniform.Root.G239.Curve
