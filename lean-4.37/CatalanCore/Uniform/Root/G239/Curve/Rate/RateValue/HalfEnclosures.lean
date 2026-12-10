module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfProof
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfDefs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ZeroUnitModel
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
theorem family_half_chart_roots (t : NodeParameter) : Nonempty (HalfChartRoots t) := by
  exact Continuation.family_half_chart_roots_proof t

theorem family_zero_chart_root (t : NodeParameter) : Nonempty (ZeroChartRoot t) := by
  exact ⟨Continuation.zeroChartRoot t⟩

#print axioms family_half_chart_roots
#print axioms family_zero_chart_root
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
