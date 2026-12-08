module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row4.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4Parts.EndpointChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row4Parts.MassChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.RateNormal.AllHornerChecks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.HornerRate
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CacheChecks.Row4
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Transport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row4
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable (s : ℚ) (hs : s=1/3 ∨ s=2/3)

#time theorem program_checked : (data s hs).program.check (data s hs).rho (data s hs).loss (data s hs).lo (data s hs).hi (data s hs).intervals piInterval=true :=
  (RowChecks.Row4.program_checked s hs)

#time theorem endpoint_checked : EndpointSyntax.check (data s hs).format (data s hs).program (data s hs).endpoint=true :=
  (RowChecks.Row4.endpoint_checked s hs)

#time theorem horner_rate_checked : (data s hs).endpoint.hornerCheck (data s hs).rate (data s hs).loss (data s hs).lo (data s hs).hi (data s hs).intervals piInterval=true :=
  RateNormal.Horner.endpoint_check_of_literals _ (94/87) _ _ _ _ _ _ _ _
    (mass_of_check _ _ (RowChecks.Row4.mass_checked s hs)) (Eq.refl _) (Eq.refl _)
    RateNormal.Horner.Passed.row4_checked

#print axioms program_checked
#print axioms endpoint_checked
#print axioms horner_rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row4
