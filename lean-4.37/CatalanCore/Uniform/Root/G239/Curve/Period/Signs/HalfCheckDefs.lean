module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfLeftZeroData
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfLeftTwoData
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfRightZeroData
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HalfRightTwoData
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.BulkCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.AnchorCheckDefs
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralCheckDefs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open RateIntegrals

def candidateHalfLeftCheck : Bool := candidateCheck nodeListScale (nodeListDelta/2) nodeListCentre
  affineFamilySlopeIntegers HalfLeftZero.coordinates (-1) 10000000000000000

def candidateHalfRightCheck : Bool := candidateCheck nodeListScale (nodeListDelta/2) nodeListCentre
  affineFamilySlopeIntegers HalfRightZero.coordinates 1 10000000000000000

def integralHalfLeftCheck : Bool := integralSignCheck Unit.unitBases 1024
  HalfLeftZero.approximation HalfLeftTwo.approximation false 7 1000000000

def integralHalfRightCheck : Bool := integralSignCheck Unit.unitBases 1024
  HalfRightZero.approximation HalfRightTwo.approximation true 7 1000000000
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
