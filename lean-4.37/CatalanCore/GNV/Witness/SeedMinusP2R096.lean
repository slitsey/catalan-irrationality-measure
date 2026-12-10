module

public import CatalanCore.GNV.Witness.SeedMinusLRows096
public import CatalanCore.GNV.Witness.SeedMinusLRows120
public import CatalanCore.GNV.Witness.SeedMinusRRows096
public import CatalanCore.GNV.Witness.SeedMinusSData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P2R096

theorem check96 : SData.cols.map (dotCheck (radix ^ 231) LRows096.r117) = RRows096.r96Raw := by
  decide +kernel

theorem check97 : SData.cols.map (dotCheck (radix ^ 231) LRows096.r118) = RRows096.r97Raw := by
  decide +kernel

theorem check98 : SData.cols.map (dotCheck (radix ^ 231) LRows096.r119) = RRows096.r98Raw := by
  decide +kernel

theorem check99 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r120) = RRows096.r99Raw := by
  decide +kernel

theorem check100 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r121) = RRows096.r100Raw := by
  decide +kernel

theorem check101 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r122) = RRows096.r101Raw := by
  decide +kernel

theorem check102 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r123) = RRows096.r102Raw := by
  decide +kernel

theorem check103 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r124) = RRows096.r103Raw := by
  decide +kernel

theorem check104 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r125) = RRows096.r104Raw := by
  decide +kernel

theorem check105 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r126) = RRows096.r105Raw := by
  decide +kernel

theorem check106 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r127) = RRows096.r106Raw := by
  decide +kernel

theorem check107 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r128) = RRows096.r107Raw := by
  decide +kernel

theorem check108 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r129) = RRows096.r108Raw := by
  decide +kernel

theorem check109 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r130) = RRows096.r109Raw := by
  decide +kernel

theorem check110 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r131) = RRows096.r110Raw := by
  decide +kernel

theorem check111 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r132) = RRows096.r111Raw := by
  decide +kernel

theorem check112 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r133) = RRows096.r112Raw := by
  decide +kernel

theorem check113 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r134) = RRows096.r113Raw := by
  decide +kernel

theorem check114 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r135) = RRows096.r114Raw := by
  decide +kernel

theorem check115 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r136) = RRows096.r115Raw := by
  decide +kernel

theorem check116 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r137) = RRows096.r116Raw := by
  decide +kernel

theorem check117 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r138) = RRows096.r117Raw := by
  decide +kernel

theorem check118 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r139) = RRows096.r118Raw := by
  decide +kernel

theorem check119 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r140) = RRows096.r119Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P2R096
