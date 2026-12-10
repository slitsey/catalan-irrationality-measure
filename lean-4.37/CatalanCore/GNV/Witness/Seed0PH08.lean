module

public import CatalanCore.GNV.Witness.Seed0DataMT

@[expose] public section

namespace CatalanCore.GNV.Witness.Seed0

theorem comp_192 : ∀ i ∈ List.range' 192 19, rowDots 211 (Mrows.getD i 0) Tcols = compRow Trows clist i := by decide +kernel

end CatalanCore.GNV.Witness.Seed0
