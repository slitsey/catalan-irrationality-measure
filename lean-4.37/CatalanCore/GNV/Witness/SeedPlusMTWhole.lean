module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusTCols
public import CatalanCore.GNV.Witness.SeedPlusMTR000
public import CatalanCore.GNV.Witness.SeedPlusMTR024
public import CatalanCore.GNV.Witness.SeedPlusMTR048
public import CatalanCore.GNV.Witness.SeedPlusMTR072
public import CatalanCore.GNV.Witness.SeedPlusMTR096
public import CatalanCore.GNV.Witness.SeedPlusMTR120
public import CatalanCore.GNV.Witness.SeedPlusMTR144
public import CatalanCore.GNV.Witness.SeedPlusMTR168
public import CatalanCore.GNV.Witness.SeedPlusMTR192

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.MTWhole

noncomputable def allRows : List (RowCheck 211 TCols.cols TCols.denom) := MTR000.rows ++ MTR024.rows ++ MTR048.rows ++ MTR072.rows ++ MTR096.rows ++ MTR120.rows ++ MTR144.rows ++ MTR168.rows ++ MTR192.rows
theorem rowLen : allRows.length = 211 := by decide +kernel
theorem product :
    (lm ((allRows.map RowCheck.vec).map Vec.raw) : Matrix (Fin 211) (Fin 211) (ZMod 1429)) *
      (cm (TCols.cols.map Vec.raw) : Matrix (Fin 211) (Fin 211) (ZMod 1429)) =
    (lm (allRows.map RowCheck.out) : Matrix (Fin 211) (Fin 211) (ZMod 1429)) :=
  product_eq (by decide) (by decide) TCols.denom TCols.denom_eq TCols.cols TCols.colLen allRows rowLen

end CatalanCore.GNV.Witness.SeedPlus.MTWhole
