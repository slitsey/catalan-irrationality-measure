module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Cover.Proof
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- Shrink a chart around each point and one exterior chart to a finite cover.
Each marked point belongs to only one larger chart. -/
theorem finite_charts {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (hpoint : ∀ z : ℂ, ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Local P C δ D U))
    (hinfty : ∃ U : Set ℂ, U ∈ cobounded ℂ ∧ Nonempty (Local P C δ D U)) :
    Nonempty (Charts P C δ D) := by
  exact CoverProof.finite_charts_proof C δ D hpoint hinfty
end Solves
end CatalanCore.Uniform.Decay.Machine.RH

