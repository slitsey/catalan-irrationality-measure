module

public import CatalanCore.GNV.Witness.SeedPlusBridge

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.SolveU

def negU (u : Nat) : List Nat := (List.range 211).map (fun j => if j = u then 1428 else 0)

end CatalanCore.GNV.Witness.SeedPlus.SolveU
