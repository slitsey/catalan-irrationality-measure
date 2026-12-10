module

public import CatalanCore.GNV.Witness.SeedMinusLRows024
public import CatalanCore.GNV.Witness.SeedMinusLRows048
public import CatalanCore.GNV.Witness.SeedMinusRRows024
public import CatalanCore.GNV.Witness.SeedMinusSData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P2R024

theorem check24 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r45) = RRows024.r24Raw := by
  decide +kernel

theorem check25 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r46) = RRows024.r25Raw := by
  decide +kernel

theorem check26 : SData.cols.map (dotCheck (radix ^ 231) LRows024.r47) = RRows024.r26Raw := by
  decide +kernel

theorem check27 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r48) = RRows024.r27Raw := by
  decide +kernel

theorem check28 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r49) = RRows024.r28Raw := by
  decide +kernel

theorem check29 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r50) = RRows024.r29Raw := by
  decide +kernel

theorem check30 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r51) = RRows024.r30Raw := by
  decide +kernel

theorem check31 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r52) = RRows024.r31Raw := by
  decide +kernel

theorem check32 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r53) = RRows024.r32Raw := by
  decide +kernel

theorem check33 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r54) = RRows024.r33Raw := by
  decide +kernel

theorem check34 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r55) = RRows024.r34Raw := by
  decide +kernel

theorem check35 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r56) = RRows024.r35Raw := by
  decide +kernel

theorem check36 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r57) = RRows024.r36Raw := by
  decide +kernel

theorem check37 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r58) = RRows024.r37Raw := by
  decide +kernel

theorem check38 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r59) = RRows024.r38Raw := by
  decide +kernel

theorem check39 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r60) = RRows024.r39Raw := by
  decide +kernel

theorem check40 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r61) = RRows024.r40Raw := by
  decide +kernel

theorem check41 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r62) = RRows024.r41Raw := by
  decide +kernel

theorem check42 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r63) = RRows024.r42Raw := by
  decide +kernel

theorem check43 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r64) = RRows024.r43Raw := by
  decide +kernel

theorem check44 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r65) = RRows024.r44Raw := by
  decide +kernel

theorem check45 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r66) = RRows024.r45Raw := by
  decide +kernel

theorem check46 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r67) = RRows024.r46Raw := by
  decide +kernel

theorem check47 : SData.cols.map (dotCheck (radix ^ 231) LRows048.r68) = RRows024.r47Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P2R024
