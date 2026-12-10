module

public import CatalanCore.GNV.Witness.SeedMinusUBCols000
public import CatalanCore.GNV.Witness.SeedMinusUBCols024
public import CatalanCore.GNV.Witness.SeedMinusUBCols048
public import CatalanCore.GNV.Witness.SeedMinusUBCols072
public import CatalanCore.GNV.Witness.SeedMinusUBCols096
public import CatalanCore.GNV.Witness.SeedMinusUBCols120
public import CatalanCore.GNV.Witness.SeedMinusUBCols144
public import CatalanCore.GNV.Witness.SeedMinusUBCols168
public import CatalanCore.GNV.Witness.SeedMinusUBCols192
public import CatalanCore.GNV.Witness.SeedMinusUBCols216

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.UBData

noncomputable def cols : List (Vec 232 true) := UBCols000.vecs ++ UBCols024.vecs ++ UBCols048.vecs ++ UBCols072.vecs ++ UBCols096.vecs ++ UBCols120.vecs ++ UBCols144.vecs ++ UBCols168.vecs ++ UBCols192.vecs ++ UBCols216.vecs
theorem cols_length : cols.length = 232 := by decide +kernel
noncomputable def mat : Matrix (Fin 232) (Fin 232) F := colMatrix cols cols_length

end CatalanCore.GNV.Witness.SeedMinus.UBData
