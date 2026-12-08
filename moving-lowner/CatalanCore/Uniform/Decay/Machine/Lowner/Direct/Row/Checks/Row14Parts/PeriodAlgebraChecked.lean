module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row14Parts.PeriodSigns
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option profiler true
set_option exponentiation.threshold 100000000
variable (s : ℚ) (hs : s=1/4 ∨ s=3/4)
#time theorem period_algebra_checked : (data s hs).period.algebra.check (data s hs).period.equations=true :=
  certificate_with_values_checked SolveAux.Period.Cases.Row14.productionCertificate _ _ _
    SolveAux.Period.Cases.Row14.production_algebraic_checked (period_signs s hs)
#print axioms period_algebra_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row14
