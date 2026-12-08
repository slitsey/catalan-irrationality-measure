module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row17.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Parts.EndpointChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row17Parts.MassChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.AllHornerChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CacheChecks.Row17
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Transport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false



#time theorem program_checked : data.program.check data.rho data.loss data.lo data.hi data.intervals piInterval=true :=
  RowChecks.Row17.program_checked

#time theorem endpoint_checked : EndpointSyntax.check data.format data.program data.endpoint=true :=
  RowChecks.Row17.endpoint_checked

#time theorem horner_rate_checked : data.endpoint.hornerCheck data.rate data.loss data.lo data.hi data.intervals piInterval=true :=
  RateNormal.Horner.endpoint_check_of_literals _ (576/503) _ _ _ _ _ _ _ _
    (mass_of_check _ _ (RowChecks.Row17.mass_checked)) (Eq.refl _) (Eq.refl _)
    RateNormal.Horner.Passed.row17_checked

#print axioms program_checked
#print axioms endpoint_checked
#print axioms horner_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row17
