module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row12First.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstParts.EndpointChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row12FirstParts.MassChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.AllHornerChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CacheChecks.Row12First
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Transport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem program_checked : (data a ha hb ).program.check (data a ha hb ).rho (data a ha hb ).loss (data a ha hb ).lo (data a ha hb ).hi (data a ha hb ).intervals piInterval=true :=
  (RowChecks.Row12First.program_checked a ha hb )

#time theorem endpoint_checked : EndpointSyntax.check (data a ha hb ).format (data a ha hb ).program (data a ha hb ).endpoint=true :=
  (RowChecks.Row12First.endpoint_checked a ha hb )

#time theorem horner_rate_checked : (data a ha hb ).endpoint.hornerCheck (data a ha hb ).rate (data a ha hb ).loss (data a ha hb ).lo (data a ha hb ).hi (data a ha hb ).intervals piInterval=true :=
  RateNormal.Horner.endpoint_check_of_literals _ (15/14) _ _ _ _ _ _ _ _
    (mass_of_check _ _ (RowChecks.Row12First.mass_checked a ha hb )) (Eq.refl _) (Eq.refl _)
    RateNormal.Horner.Passed.row12First_checked

#print axioms program_checked
#print axioms endpoint_checked
#print axioms horner_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row12First
