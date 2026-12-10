module

public import CatalanCore.GNV.Witness.SeedMinusLRows120
public import CatalanCore.GNV.Witness.SeedMinusLRows144
public import CatalanCore.GNV.Witness.SeedMinusRRows120
public import CatalanCore.GNV.Witness.SeedMinusSData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P2R120

theorem check120 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r141) = RRows120.r120Raw := by
  decide +kernel

theorem check121 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r142) = RRows120.r121Raw := by
  decide +kernel

theorem check122 : SData.cols.map (dotCheck (radix ^ 231) LRows120.r143) = RRows120.r122Raw := by
  decide +kernel

theorem check123 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r144) = RRows120.r123Raw := by
  decide +kernel

theorem check124 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r145) = RRows120.r124Raw := by
  decide +kernel

theorem check125 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r146) = RRows120.r125Raw := by
  decide +kernel

theorem check126 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r147) = RRows120.r126Raw := by
  decide +kernel

theorem check127 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r148) = RRows120.r127Raw := by
  decide +kernel

theorem check128 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r149) = RRows120.r128Raw := by
  decide +kernel

theorem check129 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r150) = RRows120.r129Raw := by
  decide +kernel

theorem check130 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r151) = RRows120.r130Raw := by
  decide +kernel

theorem check131 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r152) = RRows120.r131Raw := by
  decide +kernel

theorem check132 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r153) = RRows120.r132Raw := by
  decide +kernel

theorem check133 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r154) = RRows120.r133Raw := by
  decide +kernel

theorem check134 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r155) = RRows120.r134Raw := by
  decide +kernel

theorem check135 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r156) = RRows120.r135Raw := by
  decide +kernel

theorem check136 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r157) = RRows120.r136Raw := by
  decide +kernel

theorem check137 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r158) = RRows120.r137Raw := by
  decide +kernel

theorem check138 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r159) = RRows120.r138Raw := by
  decide +kernel

theorem check139 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r160) = RRows120.r139Raw := by
  decide +kernel

theorem check140 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r161) = RRows120.r140Raw := by
  decide +kernel

theorem check141 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r162) = RRows120.r141Raw := by
  decide +kernel

theorem check142 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r163) = RRows120.r142Raw := by
  decide +kernel

theorem check143 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r164) = RRows120.r143Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P2R120
