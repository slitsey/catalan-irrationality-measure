module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.InputPointArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData
public meta import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightData
public meta import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.InputPointArithmetic
public meta import CatalanCore.Uniform.Root.G239.Curve.Loop.RootData

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 100
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

def heightOrdinaryLabelCheck : Bool := ordinaryNodeLabelCheck unitScale 200 18 665 232
  (nodeListCentre[6]!,nodeListCentre[7]!) (nodeListCentre[8]!,nodeListCentre[9]!) oneU heightTwoU

#eval heightOrdinaryLabelCheck

theorem heightOrdinaryLabel_checked : heightOrdinaryLabelCheck=true := by decide +kernel

#print axioms heightOrdinaryLabel_checked
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
