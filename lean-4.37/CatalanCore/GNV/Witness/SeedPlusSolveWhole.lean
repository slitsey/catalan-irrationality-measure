module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusSolveCols
public import CatalanCore.GNV.Witness.SeedPlusSolveR000
public import CatalanCore.GNV.Witness.SeedPlusSolveR024
public import CatalanCore.GNV.Witness.SeedPlusSolveR048
public import CatalanCore.GNV.Witness.SeedPlusSolveR072
public import CatalanCore.GNV.Witness.SeedPlusSolveR096
public import CatalanCore.GNV.Witness.SeedPlusSolveR120
public import CatalanCore.GNV.Witness.SeedPlusSolveR144
public import CatalanCore.GNV.Witness.SeedPlusSolveR168
public import CatalanCore.GNV.Witness.SeedPlusSolveR192
public import CatalanCore.GNV.Witness.SeedPlusSolveR216

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.SolveWhole

noncomputable def allRows : List (RowCheck 232 SolveCols.cols SolveCols.denom) := SolveR000.rows ++ SolveR024.rows ++ SolveR048.rows ++ SolveR072.rows ++ SolveR096.rows ++ SolveR120.rows ++ SolveR144.rows ++ SolveR168.rows ++ SolveR192.rows ++ SolveR216.rows
theorem rowLen : allRows.length = 232 := by decide +kernel
theorem product :
    (lm ((allRows.map RowCheck.vec).map Vec.raw) : Matrix (Fin 232) (Fin 232) (ZMod 1429)) *
      (cm (SolveCols.cols.map Vec.raw) : Matrix (Fin 232) (Fin 211) (ZMod 1429)) =
    (lm (allRows.map RowCheck.out) : Matrix (Fin 232) (Fin 211) (ZMod 1429)) :=
  product_eq (by decide) (by decide) SolveCols.denom SolveCols.denom_eq SolveCols.cols SolveCols.colLen allRows rowLen

end CatalanCore.GNV.Witness.SeedPlus.SolveWhole
