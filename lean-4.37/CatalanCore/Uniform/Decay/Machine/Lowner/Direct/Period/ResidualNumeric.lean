module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.PieceDomination
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ResidualAdapter
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
open Lowner Lowner.Numbers.Box SolveAux Set
open CatalanCore.Uniform.Decay.CurveSign
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev ResidualNumericTest := IntegralCertificate → (PieceCertificate → RowFactorTriple) → Bool

/-- Function-level residual contract. Like NumericSound, all packed arithmetic
and factor payloads are shared; unlike NumericSound no sign or target is used.
The bound is uniform over any family enclosed by the same finite factor data. -/
def ResidualNumericSound (test : ResidualNumericTest) : Prop :=
  ∀ (T : Type) (certificate : IntegralCertificate) (factors : PieceCertificate → RowFactorTriple)
    (I : T → IntegralData), (∀ x,(I x).Regular) →
    (∀ pc∈certificate.pieces,∀ x,FactorsEnclose pc.a pc.h (factors pc) (I x)) →
    test certificate factors=true → ∃ M : ℝ,∀ x s,s∈Ioo (0:ℝ) 1 →
      ‖(I x).numerator s/((I x).denominator s*(I x).radical s)‖ ≤ M

def residualFromPieces (pieceTest : PieceCertificate → RowFactorTriple → Bool) : ResidualNumericTest :=
  fun certificate factors => PeriodPartition.check (fun p => pieceTest p (factors p)) 0 certificate.pieces

/-- C72's remaining implementation-specific obligation is exactly one packed
piece theorem. Everything from it through uniform family domination is generic. -/
theorem residualFromPieces_sound (pieceTest : PieceCertificate → RowFactorTriple → Bool)
    (V : PieceCertificate → ℝ → ℂ) (C : PieceCertificate → RowFactorTriple → ℝ)
    (pieceSound : ∀ p factors,pieceTest p factors=true → (p.delta:ℝ)<1 ∧
      ∀ I : IntegralData,FactorsEnclose p.a p.h factors I →
        ∀ t∈Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ),
          ‖1-(V p t)^2*(I.denominator t)^2*I.radicand t‖ ≤ (p.delta:ℝ) ∧
          ‖I.numerator t*V p t‖ ≤ C p factors) : ResidualNumericSound (residualFromPieces pieceTest) := by
  intro T certificate factors I hreg hf hc
  apply residual_partition_dominated I certificate.pieces (fun p => pieceTest p (factors p)) V
    (fun p => C p (factors p)) hc hreg
  intro p hp hcheck
  have hs := pieceSound p (factors p) hcheck
  exact ⟨hs.1,fun x t ht => hs.2 (I x) (hf p hp x) t ht⟩

def actualResidualTest (factory : LeafFactorFactory) (test : ResidualNumericTest) : ResidualTest :=
  residualTestOfNumeric test (fun cache g q lo hi => leafFactors factory cache g (.reW q) lo hi)

theorem actualResidualTest_sound (factory : LeafFactorFactory) (test : ResidualNumericTest) (hs : ResidualNumericSound test) :
    ResidualSound (factoryCacheCheck factory) (actualResidualTest factory test) := by
  intro r lo hi certificate hcache ha hh hc
  have hparts : r.format.algebraCheck lo hi=true ∧
      finiteLeafCheck r.format.geometry (.reW r.format.values.J) lo hi=true ∧
      test certificate (leafFactors factory r.kernelCache r.format.geometry (.reW r.format.values.J) lo hi)=true := by
    simpa only [actualResidualTest,residualTestOfNumeric,Bool.and_eq_true,and_assoc] using hc
  let T := {x : Fin r.format.dimension → ℝ // InBox r.lo r.hi x ∧ InBox lo hi x ∧
    ∀ e∈r.format.geometry.characteristicRows,e.eval x=0}
  let I : T → IntegralData := fun x => leafData (.reW r.format.values.J) (r.format.family.data x.val) x.val
  have hreg : ∀ x:T,(I x).Regular := fun x =>
    leaf_regular (.reW r.format.values.J) (r.format.algebra lo hi x.val x.property.2.1 x.property.2.2 ha) x.val
  have hf : ∀ pc∈certificate.pieces,∀ x:T,
      FactorsEnclose pc.a pc.h (leafFactors factory r.kernelCache r.format.geometry (.reW r.format.values.J) lo hi pc) (I x) := by
    intro pc _ x
    exact leafFactors_enclose factory r.kernelCache r.format (.reW r.format.values.J) r.lo r.hi lo hi x.val pc
      x.property.1 x.property.2.1 x.property.2.2 ha hh hcache hparts.2.1
  obtain ⟨M,hM⟩ := hs T certificate _ I hreg hf hparts.2.2
  exact ⟨M,fun x hsource hx hr s hst => hM ⟨x,hsource,hx,hr⟩ s hst⟩

#print axioms residualFromPieces_sound
#print axioms actualResidualTest_sound
end CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
