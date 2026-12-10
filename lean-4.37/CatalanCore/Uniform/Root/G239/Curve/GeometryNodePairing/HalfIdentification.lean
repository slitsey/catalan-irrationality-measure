module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ScalarBounds
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinLabels
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set RateIntegrals

theorem half_model_eq_marked (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : MarkedEnumeration (familyData t) r) (H : HalfChartRoots t) :
    ∀ k s, s∈Ioo (0:ℝ) 1 → r k (infinityPath (1/2) (5/4) 1 s)=halfPhysical H.u k s := by
  obtain ⟨Z⟩ := family_zero_chart_root t
  exact half_model_eq_marked_of_join t r hr H Z join_middle_bounds.1 join_middle_bounds.2
#print axioms half_model_eq_marked
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
