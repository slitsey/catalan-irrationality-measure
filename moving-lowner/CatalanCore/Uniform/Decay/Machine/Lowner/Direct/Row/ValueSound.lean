module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Factory
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Partition
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.CurveSign

abbrev NumericTest := IntegralCertificate → (PieceCertificate → RowFactorTriple) →
  Bool → Bool → RatInterval → Bool

/-- One backend soundness obligation, independent of all row data.
The packed producer discharges this using checked_symmetric_integral and the
partition disk estimate. The S witnesses also identify the actual principal-root product. -/
def NumericSound (test : NumericTest) : Prop :=
  ∀ {n : Nat} (leaf : ValueLeaf n) (certificate : IntegralCertificate)
    (factors : PieceCertificate → RowFactorTriple)
    (target : RatInterval) (I : IntegralData), I.Regular →
    (∀pc∈certificate.pieces,FactorsEnclose pc.a pc.h (factors pc) I) →
    test certificate factors (leafImaginary leaf) (leafNegate leaf) target=true →
    target.Contains ((leafComponent leaf).value I.value)

theorem program_heads_positive (r : CertifiedRowData)
    (hc : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true) :
    ∀p∈r.format.geometry.heads,0<p.2 := by
  have hp := (r.program.components r.rho r.loss r.lo r.hi r.intervals piInterval hc).2
  have hm : Phase.manifestCheck r.format.family (r.program.phase.ranges r.format.family)=true := by
    simp only [Phase.Table.check,Bool.and_eq_true] at hp
    tauto
  have hh : r.format.family.heads.all (fun p => decide (0<p.2))=true := by
    simp only [Phase.manifestCheck,Bool.and_eq_true] at hm
    exact hm.2
  rw [←r.format.agreement.heads]
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp hh p hp)

def actualValueCheck (factory : LeafFactorFactory) (test : NumericTest) (r : CertifiedRowData)
    (j : Fin r.format.values.leaves.length) : Bool :=
  rowValueCheck (leafFactors factory r.kernelCache) leafSelectionCheck test r j

/-- The universal row value theorem: actual geometry and original parameter
boxes feed the factor/sign factories. No per-row analytic evidence is stored. -/
theorem actualValueCheck_sound (factory : LeafFactorFactory) (test : NumericTest) (hs : NumericSound test)
    (r : CertifiedRowData)
    (hcache : factoryCacheCheck factory r=true)
    (hc : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true) :
    ValuesSound r.format r.lo r.hi r.intervals (actualValueCheck factory test r) := by
  intro j hj x hx hr
  have hb := (r.program.components r.rho r.loss r.lo r.hi r.intervals piInterval hc).1
  have ha := (r.format.baseCheck_components r.program.trace r.rho r.loss r.lo r.hi r.intervals piInterval hb).1
  have hh := program_heads_positive r hc
  have hparts : (integralBoxCheck (r.integrals j) r.lo r.hi=true ∧
      leafSelectionCheck r.format.geometry (r.format.values.leaves.get j) r.lo r.hi=true) ∧
      test (r.integrals j)
        (leafFactors factory r.kernelCache r.format.geometry (r.format.values.leaves.get j) r.lo r.hi)
        (leafImaginary (r.format.values.leaves.get j))
        (leafNegate (r.format.values.leaves.get j)) (r.intervals j)=true := by
    simpa only [actualValueCheck,rowValueCheck,Bool.and_eq_true] using hj
  have hreg : (leafData (r.format.values.leaves.get j) (r.format.family.data x) x).Regular := by
    exact leaf_regular (r.format.values.leaves.get j) (r.format.algebra r.lo r.hi x hx hr ha) x
  exact hs (r.format.values.leaves.get j) (r.integrals j) _ (r.intervals j) _ hreg
    (fun pc _ => leafFactors_enclose factory r.kernelCache r.format _ r.lo r.hi r.lo r.hi x pc hx hx hr ha hh hcache hparts.1.2)
    hparts.2

#print axioms program_heads_positive
#print axioms actualValueCheck_sound
end CatalanCore.Uniform.Decay.Machine.Direct
