module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Complete
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CheckAssembly
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ResidualSource
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Certified
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PieceSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

noncomputable def checkers : CertifiedCheckers :=
  completePackedRowCheckers KernelCache.certifiedFactory packedNumericSound ResidualKernel.packedResidualKernel

/-- A row supplies data and Boolean receipts. Every analytic theorem is fixed here once. -/
theorem check_of_parts (r : CertifiedRowData)
    (cache : factoryCacheCheck KernelCache.certifiedFactory r=true)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (leaves : ∀j : Fin r.format.values.leaves.length,
      actualValueCheck KernelCache.certifiedFactory packedNumericTest r j=true)
    (period : RowPeriod.packedPeriodCheck KernelCache.certifiedFactory packedNumericTest
      ResidualKernel.packedResidualKernel.check r=true)
    (endpoint : EndpointSyntax.check r.format r.program r.endpoint=true)
    (rate : r.endpoint.check r.rate r.loss r.lo r.hi r.intervals piInterval=true) :
    r.check checkers=true :=
  packed_check_of_parts KernelCache.certifiedFactory packedNumericSound _
    (RowPeriod.packedPeriodCheck_sound KernelCache.certifiedFactory packedNumericTest packedNumericSound
      ResidualKernel.packedResidualKernel.check ResidualKernel.packedResidualKernel.approximation
      ResidualKernel.packedResidualKernel.bound ResidualKernel.packedResidualKernel.sound)
    r cache program leaves period endpoint rate

#print axioms checkers
#print axioms check_of_parts
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
