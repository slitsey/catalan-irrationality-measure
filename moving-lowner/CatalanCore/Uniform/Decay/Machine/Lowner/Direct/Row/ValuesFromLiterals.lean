module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.GeometryChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Certified
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.CurveSign

/-- One universal binder for all rows. All arithmetic receipts are stated on
literal geometry; only equality/HEq transports connect them to actual RowData. -/
theorem actualValueChecks_of_literals (r : CertifiedRowData) (g : GeometryFormat)
    (hg : r.format.geometry=g)
    (leaves : Fin r.format.values.leaves.length → ValueLeaf g.unknownCount)
    (hl : HEq (fun j : Fin r.format.values.leaves.length => r.format.values.leaves.get j) leaves)
    (lo hi : Fin g.unknownCount → ℚ) (hlo : HEq r.lo lo) (hhi : HEq r.hi hi)
    (guards : (List.finRange r.format.values.leaves.length).all (fun j =>
      integralBoxCheck (r.integrals j) lo hi && leafSelectionCheck g (leaves j) lo hi)=true)
    (numeric : ∀j : Fin r.format.values.leaves.length,
      packedNumericTest (r.integrals j)
        (KernelCache.fastFactors r.kernelCache.bits r.kernelCache g (leaves j) lo hi)
        (leafImaginary (leaves j)) (leafNegate (leaves j)) (r.intervals j)=true) :
    ∀j,actualValueCheck KernelCache.certifiedFactory packedNumericTest r j=true := by
  cases hg
  cases hl
  cases hlo
  cases hhi
  intro j
  have hguard : integralBoxCheck (r.integrals j) r.lo r.hi=true ∧
      leafSelectionCheck r.format.geometry (r.format.values.leaves.get j) r.lo r.hi=true := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp guards j (List.mem_finRange j)
  apply actualValueCheck_of_parts KernelCache.certifiedFactory r j hguard.1 hguard.2
  simpa only [literalValueNumeric,KernelCache.certifiedFactory_factors] using numeric j
#print axioms actualValueChecks_of_literals
end CatalanCore.Uniform.Decay.Machine.Direct
