module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.EndpointChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.LiteralRateChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem rate_checked : data.endpoint.check data.rate data.loss data.lo data.hi data.intervals piInterval=true :=
  endpoint_rate_of_literals data.endpoint (187/160) _ _ _ _ _ _ _ _
    (mass_of_check _ _ mass_checked) (Eq.refl _) (Eq.refl _) literal_rate_checked
#print axioms rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
