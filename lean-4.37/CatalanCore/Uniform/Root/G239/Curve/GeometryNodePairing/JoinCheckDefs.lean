module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.JoinData
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
open CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic.Unit
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def joinPathCoefficients : PathCoefficients where
  midpoint := Poly.constant (1,5) ⟨2,0,0,0⟩
  slope := Poly.constant (1,0) ⟨2,0,0,0⟩
  bulge := Poly.constant (1,2) ⟨6,0,0,0⟩

def joinRootCheck : Bool :=
  unitCheck unitBases 1024 unitNormalized joinCoordinates joinPathCoefficients
    joinApproximation joinInverse unitThresholds &&
  decide (joinApproximation.integerMass≤3*unitScale ∧ joinInverse.integerMass≤3*unitScale)
end CatalanCore.Uniform.Root.G239.Curve.NodePairing.Arithmetic
