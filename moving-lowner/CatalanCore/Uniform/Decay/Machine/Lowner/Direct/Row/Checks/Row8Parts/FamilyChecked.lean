module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row8Parts.LiteralFamilyChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
variable (a : ℕ) (ha : 1≤a) (hb : a≤4)
#time theorem family_checked : (data a ha hb).format.family.algebraCheck Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi=true :=
  receipt_of_eq (family_matched a ha hb) (fun f => f.algebraCheck Lowner.Banded.Root.Row8.boxLo Lowner.Banded.Root.Row8.boxHi) literal_family_checked
#print axioms family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row8
