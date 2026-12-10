module

public import CatalanCore.GNV.Witness.SeedMinusTCols000
public import CatalanCore.GNV.Witness.SeedMinusTCols024
public import CatalanCore.GNV.Witness.SeedMinusTCols048
public import CatalanCore.GNV.Witness.SeedMinusTCols072
public import CatalanCore.GNV.Witness.SeedMinusTCols096
public import CatalanCore.GNV.Witness.SeedMinusTCols120
public import CatalanCore.GNV.Witness.SeedMinusTCols144
public import CatalanCore.GNV.Witness.SeedMinusTCols168
public import CatalanCore.GNV.Witness.SeedMinusTCols192

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.TData

noncomputable def cols : List (Vec 211 true) := TCols000.vecs ++ TCols024.vecs ++ TCols048.vecs ++ TCols072.vecs ++ TCols096.vecs ++ TCols120.vecs ++ TCols144.vecs ++ TCols168.vecs ++ TCols192.vecs
theorem cols_length : cols.length = 211 := by decide +kernel
noncomputable def mat : Matrix (Fin 211) (Fin 211) F := colMatrix cols cols_length

end CatalanCore.GNV.Witness.SeedMinus.TData
