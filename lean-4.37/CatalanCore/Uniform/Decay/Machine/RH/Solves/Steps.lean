module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Proof
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- The six evaluated coefficients from the uniform local bounds. -/
theorem steps_of_local_bounds {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) (D : Lenses) (hD : D.Adapted C δ)
    (X : Charts P C δ D) (hX : ChartBounds X θ L) : StepEstimates P C δ θ L := by
  exact StepsProof.steps_proof hP C D hD X hX
end Solves
end CatalanCore.Uniform.Decay.Machine.RH
