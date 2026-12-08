module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Row1.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.ProgramChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.RateChecked
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.CacheChecks.Row1
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Assembly.Transport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
open Lowner Lowner.Numbers.Box SolveAux
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

#time theorem program_checked : data.program.check data.rho data.loss data.lo data.hi data.intervals piInterval=true :=
  RowChecks.Row1.program_checked

#time theorem endpoint_checked : EndpointSyntax.check data.format data.program data.endpoint=true :=
  RowChecks.Row1.endpoint_checked

#time theorem rate_checked : data.endpoint.check data.rate data.loss data.lo data.hi data.intervals piInterval=true :=
  RowChecks.Row1.rate_checked

#print axioms program_checked
#print axioms endpoint_checked
#print axioms rate_checked
end CatalanCore.Uniform.Decay.Machine.Direct.Assembly.Row1
