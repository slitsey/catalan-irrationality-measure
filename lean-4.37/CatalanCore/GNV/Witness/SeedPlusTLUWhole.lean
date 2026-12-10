module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusTLUCols
public import CatalanCore.GNV.Witness.SeedPlusTLUR000
public import CatalanCore.GNV.Witness.SeedPlusTLUR024
public import CatalanCore.GNV.Witness.SeedPlusTLUR048
public import CatalanCore.GNV.Witness.SeedPlusTLUR072
public import CatalanCore.GNV.Witness.SeedPlusTLUR096
public import CatalanCore.GNV.Witness.SeedPlusTLUR120
public import CatalanCore.GNV.Witness.SeedPlusTLUR144
public import CatalanCore.GNV.Witness.SeedPlusTLUR168
public import CatalanCore.GNV.Witness.SeedPlusTLUR192

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.TLUWhole

noncomputable def allRows : List (RowCheck 211 TLUCols.cols TLUCols.denom) := TLUR000.rows ++ TLUR024.rows ++ TLUR048.rows ++ TLUR072.rows ++ TLUR096.rows ++ TLUR120.rows ++ TLUR144.rows ++ TLUR168.rows ++ TLUR192.rows
theorem rowLen : allRows.length = 211 := by decide +kernel
theorem product :
    (lm ((allRows.map RowCheck.vec).map Vec.raw) : Matrix (Fin 211) (Fin 211) (ZMod 1429)) *
      (cm (TLUCols.cols.map Vec.raw) : Matrix (Fin 211) (Fin 211) (ZMod 1429)) =
    (lm (allRows.map RowCheck.out) : Matrix (Fin 211) (Fin 211) (ZMod 1429)) :=
  product_eq (by decide) (by decide) TLUCols.denom TLUCols.denom_eq TLUCols.cols TLUCols.colLen allRows rowLen

end CatalanCore.GNV.Witness.SeedPlus.TLUWhole
