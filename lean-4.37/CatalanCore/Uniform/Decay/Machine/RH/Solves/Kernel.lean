module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Assembly
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Proof

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves
/-- The pointwise separable kernel bound and Lipschitz loop. -/
theorem kernel_of_local_bounds {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L ρ : ℝ} (hδ : 0 < δ) (hL : 0 < L) (D : Lenses) (hD : D.Adapted C δ)
    (X : Charts P C δ D) (hX : ChartBounds X θ L) (hρ : C.Reaches ρ) :
    KernelEstimates P δ θ L ρ := by
  exact KernelProof.kernel_of_local_bounds_proof hP C hδ D hD X hX hρ
#print axioms kernel_of_local_bounds
end Solves
end CatalanCore.Uniform.Decay.Machine.RH

