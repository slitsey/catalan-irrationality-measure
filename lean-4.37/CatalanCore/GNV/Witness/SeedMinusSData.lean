module

public import CatalanCore.GNV.Witness.SeedMinusSCols000
public import CatalanCore.GNV.Witness.SeedMinusSCols024
public import CatalanCore.GNV.Witness.SeedMinusSCols048
public import CatalanCore.GNV.Witness.SeedMinusSCols072
public import CatalanCore.GNV.Witness.SeedMinusSCols096
public import CatalanCore.GNV.Witness.SeedMinusSCols120
public import CatalanCore.GNV.Witness.SeedMinusSCols144
public import CatalanCore.GNV.Witness.SeedMinusSCols168
public import CatalanCore.GNV.Witness.SeedMinusSCols192

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.SData

noncomputable def cols : List (Vec 232 true) := SCols000.vecs ++ SCols024.vecs ++ SCols048.vecs ++ SCols072.vecs ++ SCols096.vecs ++ SCols120.vecs ++ SCols144.vecs ++ SCols168.vecs ++ SCols192.vecs
theorem cols_length : cols.length = 211 := by decide +kernel
noncomputable def mat : Matrix (Fin 232) (Fin 211) F := colMatrix cols cols_length

end CatalanCore.GNV.Witness.SeedMinus.SData
