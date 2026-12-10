module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CheckAssembly
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- Executable leaf receipt over geometry and literal data only. The design
and its helper enumeration never enter the numerical computation. -/
def literalValueNumeric (factory : LeafFactorFactory) (cache : KernelCache)
    (g : GeometryFormat) (leaf : ValueLeaf g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) (certificate : IntegralCertificate) (target : RatInterval) : Bool :=
  packedNumericTest certificate (factory.factors cache g leaf lo hi)
    (leafImaginary leaf) (leafNegate leaf) target

theorem actualValueCheck_of_parts (factory : LeafFactorFactory) (r : CertifiedRowData)
    (j : Fin r.format.values.leaves.length)
    (box : integralBoxCheck (r.integrals j) r.lo r.hi=true)
    (selection : leafSelectionCheck r.format.geometry (r.format.values.leaves.get j) r.lo r.hi=true)
    (numeric : literalValueNumeric factory r.kernelCache r.format.geometry
      (r.format.values.leaves.get j) r.lo r.hi (r.integrals j) (r.intervals j)=true) :
    actualValueCheck factory packedNumericTest r j=true := by
  simp only [actualValueCheck,rowValueCheck,Bool.and_eq_true]
  exact ⟨⟨box,selection⟩,numeric⟩

/-- Numerical rate arithmetic contains only mass and literal expressions.
A parametric design supplies its mass identity once via DesignShape. -/
def literalRateCheck {n m : ℕ} (mass rate loss : ℚ) (expression : Expr n (m+1))
    (classification : List (Guard n (m+1))) (lo hi : Fin n → ℚ)
    (values : Fin m → RatInterval) (pi : RatInterval) : Bool :=
  pi.strictPositive && checkAll
    (classification++[⟨.add expression (.neg (.const (mass*loss+rate))),.nonnegative⟩])
    lo hi (valuesWithPi values (piInverse pi))

theorem endpoint_rate_of_literals {n : ℕ} {D : ClassDRationalDesign}
    {leaves : List (ValueLeaf n)} {J : Scalar n} (c : EndpointCode D leaves J)
    (mass rate loss : ℚ) (expression : Expr n (leaves.length+1))
    (classification : List (Guard n (leaves.length+1))) (lo hi : Fin n → ℚ)
    (values : Fin leaves.length → RatInterval) (pi : RatInterval)
    (hmass : D.blocks.totalMass=mass) (hexpression : c.expression=expression)
    (hclassification : c.classificationGuards=classification)
    (h : literalRateCheck mass rate loss expression classification lo hi values pi=true) :
    c.check rate loss lo hi values pi=true := by
  simpa only [EndpointCode.check,EndpointCode.guards,EndpointCode.rateGuard,
    hmass,hexpression,hclassification,literalRateCheck] using h

/-- A single bounded-natural eliminator handles a design's finite parameters;
all geometry-only receipts are independent arguments and remain shared. -/
theorem nat_range_cases {Claim : ℕ → Prop} (first count : ℕ)
    (h : ∀i : Fin count,Claim (first+i.val)) (a : ℕ)
    (ha : first≤a) (hb : a<first+count) : Claim a := by
  have hi : a-first<count := by omega
  have he : first+(a-first)=a := by omega
  simpa only [he] using h ⟨a-first,hi⟩

#print axioms actualValueCheck_of_parts
#print axioms endpoint_rate_of_literals
#print axioms nat_range_cases
end CatalanCore.Uniform.Decay.Machine.Direct
