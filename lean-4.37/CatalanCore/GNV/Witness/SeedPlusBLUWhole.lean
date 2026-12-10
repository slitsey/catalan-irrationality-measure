module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusBLUCols
public import CatalanCore.GNV.Witness.SeedPlusBLUR000
public import CatalanCore.GNV.Witness.SeedPlusBLUR024
public import CatalanCore.GNV.Witness.SeedPlusBLUR048
public import CatalanCore.GNV.Witness.SeedPlusBLUR072
public import CatalanCore.GNV.Witness.SeedPlusBLUR096
public import CatalanCore.GNV.Witness.SeedPlusBLUR120
public import CatalanCore.GNV.Witness.SeedPlusBLUR144
public import CatalanCore.GNV.Witness.SeedPlusBLUR168
public import CatalanCore.GNV.Witness.SeedPlusBLUR192
public import CatalanCore.GNV.Witness.SeedPlusBLUR216

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.BLUWhole

noncomputable def allRows : List (RowCheck 232 BLUCols.cols BLUCols.denom) := BLUR000.rows ++ BLUR024.rows ++ BLUR048.rows ++ BLUR072.rows ++ BLUR096.rows ++ BLUR120.rows ++ BLUR144.rows ++ BLUR168.rows ++ BLUR192.rows ++ BLUR216.rows
theorem rowLen : allRows.length = 232 := by decide +kernel
theorem product :
    (lm ((allRows.map RowCheck.vec).map Vec.raw) : Matrix (Fin 232) (Fin 232) (ZMod 1429)) *
      (cm (BLUCols.cols.map Vec.raw) : Matrix (Fin 232) (Fin 232) (ZMod 1429)) =
    (lm (allRows.map RowCheck.out) : Matrix (Fin 232) (Fin 232) (ZMod 1429)) :=
  product_eq (by decide) (by decide) BLUCols.denom BLUCols.denom_eq BLUCols.cols BLUCols.colLen allRows rowLen

end CatalanCore.GNV.Witness.SeedPlus.BLUWhole
