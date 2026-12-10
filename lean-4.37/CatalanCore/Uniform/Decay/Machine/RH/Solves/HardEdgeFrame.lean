module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Chart

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- The exact four-by-four chart at -1, including the spectator and uncoupling factors. -/
theorem hard_edge_chart {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ} (hδ : 0 < δ)
    (D : Lenses) (hD : D.Adapted C δ) :
    ∃ U : Set ℂ, (-1 : ℂ) ∈ U ∧ Nonempty (Local P C δ D U) := by
  exact HardEdge.hard_edge_local hP C D hD
end Solves
end CatalanCore.Uniform.Decay.Machine.RH

