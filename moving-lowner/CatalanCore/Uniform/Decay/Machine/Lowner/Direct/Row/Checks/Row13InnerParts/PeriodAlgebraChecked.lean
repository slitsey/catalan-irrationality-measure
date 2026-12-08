module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row13InnerParts.PeriodSigns
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem period_algebra_checked : (data a ha hb ).period.algebra.check (data a ha hb ).period.equations=true :=
  certificate_with_values_checked SolveAux.Period.Cases.Row13Inner.productionCertificate _ _ _
    SolveAux.Period.Cases.Row13Inner.production_algebraic_checked (period_signs a ha hb )
#print axioms period_algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row13Inner
