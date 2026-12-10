module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.CubicLabel
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem node_pairing (t : NodeParameter) : NodeInfinityPairing (familyData t) := by
  intro r ha hq hi hinf hz hone
  let hr : MarkedEnumeration (familyData t) r := ⟨ha,hq,hi,hinf,hz,hone⟩
  obtain ⟨H⟩ := family_half_chart_roots t
  constructor
  · exact node_value_from_half_limit zeroRoot zeroRoot_checked rfl rfl rfl t (r 0)
      (ha 0) (hq 0) (halfPhysical H.u 0 1) (halfRootCentre 0)
      (marked_cubic_limit_zero t r hr H 0) (half_endpoint_close t H 0)
      anchor_centres_match.1 rfl
  · exact node_value_from_half_limit threeRoot threeRoot_checked rfl rfl rfl t (r 3)
      (ha 3) (hq 3) (halfPhysical H.u 3 1) (halfRootCentre 3)
      (marked_cubic_limit_zero t r hr H 3) (half_endpoint_close t H 3)
      anchor_centres_match.2 rfl
#print axioms node_pairing
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
