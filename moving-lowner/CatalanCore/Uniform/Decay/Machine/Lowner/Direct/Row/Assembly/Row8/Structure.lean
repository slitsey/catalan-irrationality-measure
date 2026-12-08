module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row8.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.EndpointChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.MassChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.AllHornerChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CacheChecks.Row8
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Transport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row8
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem program_checked : (data a ha hb).program.check (data a ha hb).rho (data a ha hb).loss (data a ha hb).lo (data a ha hb).hi (data a ha hb).intervals piInterval=true :=
  (RowChecks.Row8.program_checked a ha hb)

#time theorem endpoint_checked : EndpointSyntax.check (data a ha hb).format (data a ha hb).program (data a ha hb).endpoint=true :=
  (RowChecks.Row8.endpoint_checked a ha hb)

#time theorem horner_rate_checked : (data a ha hb).endpoint.hornerCheck (data a ha hb).rate (data a ha hb).loss (data a ha hb).lo (data a ha hb).hi (data a ha hb).intervals piInterval=true :=
  RateNormal.Horner.endpoint_check_of_literals _ (177/164) _ _ _ _ _ _ _ _
    (mass_of_check _ _ (RowChecks.Row8.mass_checked a ha hb)) (Eq.refl _) (Eq.refl _)
    RateNormal.Horner.Passed.row8_checked

#print axioms program_checked
#print axioms endpoint_checked
#print axioms horner_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row8
