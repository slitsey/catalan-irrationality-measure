module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row19Parts.PeriodSigns
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem period_algebra_checked : data.period.algebra.check data.period.equations=true :=
  certificate_with_values_checked SolveAux.Period.Cases.Row19.productionCertificate _ _ _
    SolveAux.Period.Cases.Row19.production_algebraic_checked period_signs
#print axioms period_algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row19
