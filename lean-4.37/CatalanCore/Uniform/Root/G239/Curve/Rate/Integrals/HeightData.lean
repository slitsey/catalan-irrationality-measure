module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightSeedData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineFamilyData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineParameterJets
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticHeightCheck

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

def heightPhysicalSlopes : List ℤ := [nodeListScale,affineFamilySlopeIntegers[0]!,
  affineFamilySlopeIntegers[1]!,affineFamilySlopeIntegers[2]!,affineFamilySlopeIntegers[5]!,
  affineFamilySlopeIntegers[6]!,affineFamilySlopeIntegers[7]!,affineFamilySlopeIntegers[8]!]

def heightParameterJets : ParameterJets := affineParameterJets unitBases 2048 unitScale 32
  nodeListCentre heightPhysicalSlopes nodeListDelta ⟨13,13,0,0⟩

def heightZeroInput : RootInput := ⟨heightZeroU,heightZeroJ,100,100,true⟩
def heightTwoInput : RootInput := ⟨heightTwoU,heightTwoJ,100,100,false⟩
def heightThreeInput : RootInput := ⟨heightThreeU,heightThreeJ,100,100,true⟩

def heightJointCheck : Bool := quadraticHeightCheck unitBases 2048 unitScale 32 232 unitNormalized
  heightParameterJets (Poly.constant (-2,0)) (Poly.constant (1,0) ⟨1,0,0,0⟩)
  heightZeroInput heightTwoInput heightThreeInput 1000000 10000000000 265483 250

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
