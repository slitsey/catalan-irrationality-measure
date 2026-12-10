module

public import CatalanCore.GNV.Witness.SeedMinusUTCols000
public import CatalanCore.GNV.Witness.SeedMinusUTCols024
public import CatalanCore.GNV.Witness.SeedMinusUTCols048
public import CatalanCore.GNV.Witness.SeedMinusUTCols072
public import CatalanCore.GNV.Witness.SeedMinusUTCols096
public import CatalanCore.GNV.Witness.SeedMinusUTCols120
public import CatalanCore.GNV.Witness.SeedMinusUTCols144
public import CatalanCore.GNV.Witness.SeedMinusUTCols168
public import CatalanCore.GNV.Witness.SeedMinusUTCols192

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.UTData

noncomputable def cols : List (Vec 211 true) := UTCols000.vecs ++ UTCols024.vecs ++ UTCols048.vecs ++ UTCols072.vecs ++ UTCols096.vecs ++ UTCols120.vecs ++ UTCols144.vecs ++ UTCols168.vecs ++ UTCols192.vecs
theorem cols_length : cols.length = 211 := by decide +kernel
noncomputable def mat : Matrix (Fin 211) (Fin 211) F := colMatrix cols cols_length

end CatalanCore.GNV.Witness.SeedMinus.UTData
