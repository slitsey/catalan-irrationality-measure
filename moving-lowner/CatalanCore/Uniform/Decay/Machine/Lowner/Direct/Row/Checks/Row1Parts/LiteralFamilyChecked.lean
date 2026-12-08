module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Checks.Row1Parts.TopChecked
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
open Lowner Lowner.Numbers.Box SolveAux
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option profiler true
set_option exponentiation.threshold 100000000
#time theorem literal_family_checked : Lowner.Banded.Root.Row1.family.algebraCheck Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi=true :=
  family_check_of_receipts Lowner.Banded.Root.Row1.family Lowner.Banded.Root.Row1.boxLo Lowner.Banded.Root.Row1.boxHi
    Lowner.Banded.Root.Row1.coordinate_check Lowner.Banded.Root.Row1.degree_check
    (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_0 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_1 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_2 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_3 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_4 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_5 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_6 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_7 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_8 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_9 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_10 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_11 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_12 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_13 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_14 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_15 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_16 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_17 (CheckedList.cons Lowner.Banded.Root.Row1.algebra_guard_18 CheckedList.nil)))))))))))))))))))

#print axioms literal_family_checked
end CatalanCore.Uniform.Decay.Machine.Direct.RowChecks.Row1
