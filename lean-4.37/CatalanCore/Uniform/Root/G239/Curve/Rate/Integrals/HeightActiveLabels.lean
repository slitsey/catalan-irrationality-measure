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

def heightZeroLabelCheck : Bool := activeNodeLabelCheck unitScale 200 10 (-16,-11) 25 unitU heightZeroU

def heightThreeLabelCheck : Bool := activeNodeLabelCheck unitScale 200 10 (-16,-11) 25 threeU heightThreeU

#eval heightZeroLabelCheck
#eval heightThreeLabelCheck

theorem heightZeroLabel_checked : heightZeroLabelCheck=true := by decide +kernel

theorem heightThreeLabel_checked : heightThreeLabelCheck=true := by decide +kernel

#print axioms heightZeroLabel_checked
#print axioms heightThreeLabel_checked
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
