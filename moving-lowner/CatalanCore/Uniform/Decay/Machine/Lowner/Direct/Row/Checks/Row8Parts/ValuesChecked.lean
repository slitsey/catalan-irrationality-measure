module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.PhaseChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem literal_values_checked : Lowner.Banded.Root.Row8.values.check Lowner.Banded.Root.Row8.rho
    Lowner.Banded.Root.Row8.loss Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi
    RowCases.Row8.intervals piInterval=true := by decide +kernel
#print axioms literal_values_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
