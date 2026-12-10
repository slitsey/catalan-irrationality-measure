module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CandidateCheckDefs

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
open RateIntegrals

def candidateLeftCheck : Bool := candidateCheck nodeListScale nodeListDelta nodeListCentre
  affineFamilySlopeIntegers LeftZero.coordinates (-1) 10000000000000000

def candidateRightCheck : Bool := candidateCheck nodeListScale nodeListDelta nodeListCentre
  affineFamilySlopeIntegers Unit.unitCoordinates 1 10000000000000000

end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns.Arithmetic
