module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Proof

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- The three terminating-cut charts: 0, 1, and infinity. -/
theorem marked_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) (a : Option (Fin 2)) :
    ∃ U : Set ℂ, (match a with | none => U ∈ cobounded ℂ | some b => (b.val : ℂ) ∈ U) ∧
      Nonempty (Local P C δ D U) := by
  exact Marked.all_charts hP C hδ D hD a
end Solves
end CatalanCore.Uniform.Decay.Machine.RH
