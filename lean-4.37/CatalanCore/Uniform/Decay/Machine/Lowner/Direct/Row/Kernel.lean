module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Backend
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

/-- One frozen packed numeric checker, one source bundle and one universally
sound period checker instantiate the sole generic row theorem. -/
def packedRowCheckers (factory : LeafFactorFactory) (hs : NumericSound packedNumericTest)
    (periodCheck : CertifiedRowData → Bool)
    (periodSound : ∀r,factoryCacheCheck factory r=true →
      r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true →
      periodCheck r=true → ExactSolution r.format r.lo r.hi) : CertifiedCheckers :=
  guardedCheckers (factoryCacheCheck factory) (actualValueCheck factory packedNumericTest)
    (actualValueCheck_sound factory packedNumericTest hs) periodCheck periodSound

theorem packed_curve_of_check (factory : LeafFactorFactory) (hs : NumericSound packedNumericTest)
    (periodCheck : CertifiedRowData → Bool)
    (periodSound : ∀r,factoryCacheCheck factory r=true →
      r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true →
      periodCheck r=true → ExactSolution r.format r.lo r.hi)
    (r : CertifiedRowData) (hc : r.check (packedRowCheckers factory hs periodCheck periodSound)=true) :
    Nonempty (Lowner.Rows.SolvingCurve r.design r.rate r.rho) :=
  r.curve_of_check (packedRowCheckers factory hs periodCheck periodSound) hc

#print axioms packedRowCheckers
#print axioms packed_curve_of_check
end CatalanCore.Uniform.Decay.Machine.Direct
