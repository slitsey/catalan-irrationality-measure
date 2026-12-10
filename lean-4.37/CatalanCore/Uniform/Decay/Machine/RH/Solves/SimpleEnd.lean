module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ChartProved

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- The six simple ends use one theorem, with the active sheet pair supplied as data. -/
theorem simple_end_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (e : ℝ) (a b : Fin 4)
    (he : ∃ i : Fin 6, simplePoint C i = e ∧ simplePair i = (a, b)) :
    ∃ U : Set ℂ, (e : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  exact SimpleEnd.simple_end_chart_proved hP C hδ D hD e a b he
end Solves
end CatalanCore.Uniform.Decay.Machine.RH
