module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ResidualType
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Kernel
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.Complete
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct

/-- Values and both sharp endpoints use the SAME frozen packed integral
checker. The wide residual alone supplies the period dominator. -/
def completePackedRowCheckers (factory : LeafFactorFactory)
    (hNumeric : NumericSound packedNumericTest) (residual : PackedResidualKernel) : CertifiedCheckers :=
  packedRowCheckers factory hNumeric
    (RowPeriod.packedPeriodCheck factory packedNumericTest residual.check)
    (RowPeriod.packedPeriodCheck_sound factory packedNumericTest hNumeric residual.check
      residual.approximation residual.bound residual.sound)

theorem complete_curve_of_check (factory : LeafFactorFactory)
    (hNumeric : NumericSound packedNumericTest) (residual : PackedResidualKernel)
    (r : CertifiedRowData) (hc : r.check (completePackedRowCheckers factory hNumeric residual)=true) :
    Nonempty (Lowner.Rows.SolvingCurve r.design r.rate r.rho) :=
  r.curve_of_check (completePackedRowCheckers factory hNumeric residual) hc

#print axioms completePackedRowCheckers
#print axioms complete_curve_of_check
end CatalanCore.Uniform.Decay.Machine.Direct
