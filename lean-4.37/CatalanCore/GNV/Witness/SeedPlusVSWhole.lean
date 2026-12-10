module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusSolveCols
public import CatalanCore.GNV.Witness.SeedPlusVSR000
public import CatalanCore.GNV.Witness.SeedPlusVSR024
public import CatalanCore.GNV.Witness.SeedPlusVSR048
public import CatalanCore.GNV.Witness.SeedPlusVSR072
public import CatalanCore.GNV.Witness.SeedPlusVSR096
public import CatalanCore.GNV.Witness.SeedPlusVSR120
public import CatalanCore.GNV.Witness.SeedPlusVSR144
public import CatalanCore.GNV.Witness.SeedPlusVSR168
public import CatalanCore.GNV.Witness.SeedPlusVSR192

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.VSWhole

noncomputable def allRows : List (RowCheck 232 SolveCols.cols SolveCols.denom) := VSR000.rows ++ VSR024.rows ++ VSR048.rows ++ VSR072.rows ++ VSR096.rows ++ VSR120.rows ++ VSR144.rows ++ VSR168.rows ++ VSR192.rows
theorem rowLen : allRows.length = 211 := by decide +kernel
theorem product :
    (lm ((allRows.map RowCheck.vec).map Vec.raw) : Matrix (Fin 211) (Fin 232) (ZMod 1429)) *
      (cm (SolveCols.cols.map Vec.raw) : Matrix (Fin 232) (Fin 211) (ZMod 1429)) =
    (lm (allRows.map RowCheck.out) : Matrix (Fin 211) (Fin 211) (ZMod 1429)) :=
  product_eq (by decide) (by decide) SolveCols.denom SolveCols.denom_eq SolveCols.cols SolveCols.colLen allRows rowLen

end CatalanCore.GNV.Witness.SeedPlus.VSWhole
