module

public import CatalanCore.GNV.Witness.Seed0DataMT
public import CatalanCore.GNV.Witness.Seed0DataLUT

@[expose] public section

namespace CatalanCore.GNV.Witness.Seed0

theorem cyclu_192 : ∀ i ∈ List.range' 192 19, rowDots 211 (LTrows.getD i 0) UTcols = dec 211 (Trows.getD i 0) := by decide +kernel

end CatalanCore.GNV.Witness.Seed0
