module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.ResidualAdapter
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.PathFacts
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactorySound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
open Lowner Lowner.Numbers.Box SolveAux SolveAux.Period Set MeasureTheory
open CatalanCore.Uniform.Decay.CurveSign
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Both endpoints use exactly the NumericTest used by the value backend. -/
def actualIntegralTest (factory : LeafFactorFactory) (test : NumericTest) : IntegralTest :=
  integralTestOfNumeric test
    (fun cache g q lo hi => leafFactors factory cache g (.reW q) lo hi)

theorem actual_endpoint_sound (factory : LeafFactorFactory) (test : NumericTest) (hs : NumericSound test)
    (r : CertifiedRowData) (hd : r.period.dimension=r.format.dimension)
    (hcache : factoryCacheCheck factory r=true)
    (hp : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true) (ctx : Context r hd)
    (right : Bool) :
    let region := if right then PeriodRegion.right else PeriodRegion.left
    let certificate := if right then r.period.rightIntegral else r.period.leftIntegral
    let target := if right then r.period.algebra.rightValue else r.period.algebra.leftValue
    let t := if right then r.period.algebra.thi else r.period.algebra.tlo
    let box := if right then r.period.algebra.right else r.period.algebra.left
    factoryCacheCheck factory (endpointRow r hd right)=true →
    actualIntegralTest factory test (endpointRow r hd right) (imageLo r hd region) (imageHi r hd region) certificate target=true →
    ∀ y,InBox box.lo box.hi y → (∀ i,(r.period.equations i).eval (Fin.cons (t:ℝ) y)=0) →
      target.Contains (junctionIntegral r.format (restore r hd (Fin.cons (t:ℝ) y))) := by
  dsimp only
  intro hEndCache hc y hy he
  let er := endpointRow r hd right
  let region := if right then PeriodRegion.right else PeriodRegion.left
  let certificate := if right then r.period.rightIntegral else r.period.leftIntegral
  let target := if right then r.period.algebra.rightValue else r.period.algebra.leftValue
  let t := if right then r.period.algebra.thi else r.period.algebra.tlo
  let x := restore r hd (Fin.cons (t:ℝ) y)
  let lo := imageLo r hd region
  let hi := imageHi r hd region
  have hsource : InBox (sourceLo r.period region) (sourceHi r.period region) (Fin.cons (t:ℝ) y) := by
    cases right <;> exact pack_inBox _ _ _ _ ⟨le_rfl,le_rfl⟩ hy
  have hx : InBox lo hi x := image_contains r hd region hsource
  have hr := ctx.rows_zero _ he
  have hh := program_heads_positive r hp
  have hparts : r.format.algebraCheck lo hi=true ∧
      finiteLeafCheck r.format.geometry (.reW r.format.values.J) lo hi=true ∧
      test certificate (leafFactors factory er.kernelCache r.format.geometry (.reW r.format.values.J) lo hi)
        false false target=true := by
    simpa only [actualIntegralTest,integralTestOfNumeric,endpointRow, er, lo, hi, region, certificate, target, Bool.and_eq_true,and_assoc] using hc
  have hreg := leaf_regular (.reW r.format.values.J)
    (r.format.algebra lo hi x hx hr hparts.1) x
  exact hs (.reW r.format.values.J) certificate _ target _ hreg
    (fun pc _ => leafFactors_enclose factory er.kernelCache r.format (.reW r.format.values.J) er.lo er.hi lo hi x pc hx hx hr hparts.1 hh hEndCache hparts.2.1)
    hparts.2.2

/-- A single universal producer bundle, with only the packed arithmetic
soundness theorems left as backend parameters. -/
def actualProducerSound (factory : LeafFactorFactory) (test : NumericTest) (hs : NumericSound test)
    (residual : ResidualTest) (hr : ResidualSound (factoryCacheCheck factory) residual) :
    ProducerSound (factoryCacheCheck factory) (actualIntegralTest factory test) residual where
  measurable := fun r hd _ hp ctx => path_measurable r hd hp ctx
  continuous := fun r hd _ hp ctx g hg s hs =>
    path_pointwise_continuous r hd hp ctx (program_heads_positive r hp) g hg s hs
  dominated := fun r hd hcache hp ctx hc g hg =>
    residualSound_dominated (factoryCacheCheck factory) residual hr r hd hcache ctx (program_heads_positive r hp) hc g hg
  endpoint := actual_endpoint_sound factory test hs

def actualPeriodCheck (factory : LeafFactorFactory) (test : NumericTest) (residual : ResidualTest) (r : CertifiedRowData) : Bool :=
  check (factoryCacheCheck factory) (actualIntegralTest factory test) residual r

theorem actualPeriodCheck_sound (factory : LeafFactorFactory) (test : NumericTest) (hs : NumericSound test)
    (residual : ResidualTest) (hr : ResidualSound (factoryCacheCheck factory) residual) (r : CertifiedRowData)
    (hcache : factoryCacheCheck factory r=true)
    (hp : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (hc : actualPeriodCheck factory test residual r=true) : ExactSolution r.format r.lo r.hi :=
  check_sound (factoryCacheCheck factory) _ _ (actualProducerSound factory test hs residual hr) r hcache hp hc

#print axioms path_measurable
#print axioms path_pointwise_continuous
#print axioms actual_endpoint_sound
#print axioms actualPeriodCheck_sound
end CatalanCore.Uniform.Decay.Machine.Direct.RowPeriod
