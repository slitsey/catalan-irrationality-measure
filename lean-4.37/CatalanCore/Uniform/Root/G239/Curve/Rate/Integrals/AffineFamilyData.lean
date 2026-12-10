module

public import CatalanCore.Uniform.Root.G239.Curve.NodePolynomialData
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffineResidual

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

def affineFamilySlopeIntegers : List ℤ := raw_ints% [0x42fa70cfe1eb573a629a0,-0x25b8433c79c2ddb470a89,-0x236d474eea183f1c5d642,-0x216f67b977890071919e,-0x59b502f74e942a46942c,-0x7a4347a3e3df199f49f3,-0x817185e0c11025a4f99b,0x369ec223986829821da6,-0x44640befa343d517d13e]

def affineFamilyCheck : Bool := affineResidualCheck nodeListScale nodeListDelta nodeListCentre
  affineFamilySlopeIntegers 11 10000000000000 nodeRawEquations nodeListPreconditioner

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
