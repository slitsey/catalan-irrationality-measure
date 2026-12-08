module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.ScientificRate
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class

theorem values_check_of_actual (r : CertifiedRowData)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (leaves : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest r j=true) :
    valuesCheck (checkers.valueCheck r)=true := by
  apply r.values_check_of_leaves checkers
  intro j
  change (_ && _)=true
  simpa only [Bool.and_eq_true] using And.intro program (leaves j)

theorem period_check_of_actual (r : CertifiedRowData)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (period : RowPeriod.packedPeriodCheck KernelCache.certifiedFactory packedNumericTest
      ResidualKernel.packedResidualKernel.check r=true) : checkers.periodCheck r=true := by
  change (_ && _)=true
  simpa only [Bool.and_eq_true] using And.intro program period

/-- Uniform final row consumer; the rate provider may use any sound endpoint checker. -/
theorem measure_of_actual_parts (r : CertifiedRowData) (s : ScientificBounds)
    {D : ClassDRationalDesign} (hd : r.design=D) {Claim : Prop}
    (hrate : r.rate=s.rateRat) (hrho : r.rho=s.rhoRat)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (cache : factoryCacheCheck KernelCache.certifiedFactory r=true)
    (leaves : ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest r j=true)
    (period : RowPeriod.packedPeriodCheck KernelCache.certifiedFactory packedNumericTest
      ResidualKernel.packedResidualKernel.check r=true)
    (rate : RateAtSolutions r program)
    (content : ∀N : Numbers D,RateCheck N s.rateReal s.rhoReal→Claim) : Claim :=
  measure_of_scientific_parts r s hd hrate hrho program cache
    (values_check_of_actual r program leaves) (period_check_of_actual r program period) rate content

#print axioms values_check_of_actual
#print axioms period_check_of_actual
#print axioms measure_of_actual_parts
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
