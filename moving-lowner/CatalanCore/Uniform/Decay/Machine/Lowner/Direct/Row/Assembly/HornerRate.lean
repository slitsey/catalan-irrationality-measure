module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Rate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.HornerLiteralSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly
open Lowner Lowner.Numbers.Box Lowner.Banded.Root SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem rateAtSolutions_of_hornerCheck (r : CertifiedRowData)
    (program : r.program.check r.rho r.loss r.lo r.hi r.intervals piInterval=true)
    (endpoint : checkers.endpointCheck r=true)
    (rate : r.endpoint.hornerCheck r.rate r.loss r.lo r.hi r.intervals piInterval=true) :
    RateAtSolutions r program := by
  intro x hx hr hz hv
  have ha := (r.format.baseCheck_components r.program.trace r.rho r.loss r.lo r.hi r.intervals piInterval
    (r.program.components r.rho r.loss r.lo r.hi r.intervals piInterval program).1).1
  let N := numbers_of_solution r.format r.program r.lo r.hi x hx hr hz
    r.rho r.loss r.intervals hv piInterval pi_contains program
  have he : ∀j,(r.intervals j).Contains (actualValues r.format.values.leaves N.toNumbersAlgebra x j) := by
    intro j
    change (r.intervals j).Contains (actualValues r.format.values.leaves
      (r.format.algebra r.lo r.hi x hx hr ha) x j)
    rw [←r.format.actualValue_eq r.lo r.hi x hx hr ha j]
    exact hv j
  exact r.endpoint.hornerCheck_sound N x (checkers.endpointSound r endpoint program x hx hr hz hv)
    r.rate r.rho r.loss
    (numbers_of_solution_rho r.format r.program r.lo r.hi x hx hr hz r.rho r.loss r.intervals hv
      piInterval pi_contains program) rfl r.lo r.hi hx r.intervals he piInterval pi_contains rate

#print axioms rateAtSolutions_of_hornerCheck
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly

