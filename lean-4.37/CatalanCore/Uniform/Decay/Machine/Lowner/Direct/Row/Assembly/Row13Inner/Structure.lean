module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row13Inner.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.EndpointChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.MassChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.AllHornerChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CacheChecks.Row13Inner
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Transport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (a : ℕ) (ha : 1≤a) (hb : a≤4)

#time theorem program_checked : (data a ha hb ).program.check (data a ha hb ).rho (data a ha hb ).loss (data a ha hb ).lo (data a ha hb ).hi (data a ha hb ).intervals piInterval=true :=
  (RowChecks.Row13Inner.program_checked a ha hb )

#time theorem endpoint_checked : EndpointSyntax.check (data a ha hb ).format (data a ha hb ).program (data a ha hb ).endpoint=true :=
  (RowChecks.Row13Inner.endpoint_checked a ha hb )

#time theorem horner_rate_checked : (data a ha hb ).endpoint.hornerCheck (data a ha hb ).rate (data a ha hb ).loss (data a ha hb ).lo (data a ha hb ).hi (data a ha hb ).intervals piInterval=true :=
  RateNormal.Horner.endpoint_check_of_literals _ (15/14) _ _ _ _ _ _ _ _
    (mass_of_check _ _ (RowChecks.Row13Inner.mass_checked a ha hb )) (Eq.refl _) (Eq.refl _)
    RateNormal.Horner.Passed.row13Inner_checked

#print axioms program_checked
#print axioms endpoint_checked
#print axioms horner_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row13Inner
