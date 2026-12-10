module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointRaw
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H0Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H1Data
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.H2Data
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Arithmetic

def anchorDifferenceNumerators : (ℤ×ℤ)×(ℤ×ℤ) :=
  let u0 := endpointRaw unitU true
  let u3 := endpointRaw threeU true
  let h0 := endpointRaw H0.approximation false
  let h1 := endpointRaw H1.approximation false
  let h2 := endpointRaw H2.approximation false
  let S : ℤ := unitScale
  let c8 := unitCentre[8]!
  let c9 := unitCentre[9]!
  ((145*(4*c8-u0.1)-290*h0.1+89*S,
    145*(4*c9-u0.2)-290*h0.2-178*S),
   (145*(4*c8-u3.1)+3047*S+290*(h0.1+h1.1+h2.1),
    145*(4*c9-u3.2)+736*S+290*(h0.2+h1.2+h2.2)))

theorem anchor_matching_checked :
    1000000*pairL1 anchorDifferenceNumerators.1≤580*unitScale ∧
    1000000*pairL1 anchorDifferenceNumerators.2≤580*unitScale := by
  decide +kernel
#print axioms anchor_matching_checked
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
