module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Core
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The endpoint provider proves a RateCheck proposition at the actual solution. -/
def RateAtSolutions (r : CertifiedRowData)
    (hp : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true) : Prop :=
  ∀(x : Fin r.format.dimension→ℝ) (hx : InBox r.lo r.hi x)
    (hr : ∀e∈r.format.geometry.characteristicRows,e.eval x=0)
    (hz : r.format.junctionValue x=0)
    (hv : ∀j,(r.intervals j).Contains (r.format.actualValue x j)),
    RateCheck (numbers_of_solution r.format r.program r.lo r.hi x hx hr hz
      r.rho r.loss r.intervals hv piInterval pi_contains hp) r.rate r.rho

theorem numbers_rate_of_parts (r : CertifiedRowData)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (cache : checkers.cacheCheck r=true)
    (values : valuesCheck (checkers.valueCheck r)=true)
    (period : checkers.periodCheck r=true)
    (rate : RateAtSolutions r program) :
    ∃N : Numbers r.design,RateCheck N r.rate r.rho := by
  obtain ⟨x,hx,hr,hz⟩ := checkers.periodSound r cache period
  have ha := (r.format.baseCheck_components r.program.trace r.rho r.loss r.lo r.hi r.intervals piInterval
    (r.program.components r.rho r.loss r.lo r.hi r.intervals piInterval program).1).1
  have hv := values_of_checks r.format r.lo r.hi r.intervals (checkers.valueCheck r)
    (checkers.valueSound r cache) values ha x hx hr
  have hzero : r.format.junctionValue x=0 :=
    (junctionValue_eq_integral r.format r.lo r.hi x hx hr ha).trans hz
  exact ⟨_,rate x hx hr hzero hv⟩

theorem measure_of_parts (r : CertifiedRowData) {Claim : Prop}
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (cache : checkers.cacheCheck r=true) (values : valuesCheck (checkers.valueCheck r)=true)
    (period : checkers.periodCheck r=true) (rate : RateAtSolutions r program)
    (content : ∀N : Numbers r.design,RateCheck N r.rate r.rho→Claim) : Claim := by
  obtain ⟨N,hN⟩ := numbers_rate_of_parts r program cache values period rate
  exact content N hN

#print axioms numbers_rate_of_parts
#print axioms measure_of_parts
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly
