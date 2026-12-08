module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.FastLeafChecks.Literals
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Numbers.Box SolveAux
attribute [local irreducible] packedNumericTest KernelCache.factors KernelCache.finiteKFactors finiteShortSDFactors

def finiteLeaf {n : ℕ} : ValueLeaf n → Bool
  | .V _ | .reW _ | .imW _ => true
  | _ => false

theorem fastFactors_eq_factors (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (leaf : ValueLeaf g.unknownCount) (lo hi : Fin g.unknownCount → ℚ)
    (hf : finiteLeaf leaf=true) :
    KernelCache.fastFactors bits cache g leaf lo hi=KernelCache.factors bits cache g leaf lo hi := by
  cases leaf <;> simp only [finiteLeaf,Bool.false_eq_true] at hf
  all_goals rfl

theorem finiteFastReceipt (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (leaf : ValueLeaf g.unknownCount) (lo hi : Fin g.unknownCount → ℚ)
    (certificate : IntegralCertificate) (imaginary : Bool) (hf : finiteLeaf leaf=true)
    (hc : certificateLeafCheck bits cache g leaf lo hi certificate imaginary=true) :
    fastCertificateLeafCheck bits cache g leaf lo hi certificate imaginary=true := by
  have hn : leafNegate leaf=false := by
    cases leaf <;> simp only [finiteLeaf,Bool.false_eq_true] at hf
    all_goals rfl
  unfold fastCertificateLeafCheck
  rw [hn]
  simp only [Bool.false_eq_true,ite_false]
  rw [fastFactors_eq_factors bits cache g leaf lo hi hf]
  exact hc
#print axioms fastFactors_eq_factors
#print axioms finiteFastReceipt
end CatalanCore.Uniform.Decay.Machine.Direct
