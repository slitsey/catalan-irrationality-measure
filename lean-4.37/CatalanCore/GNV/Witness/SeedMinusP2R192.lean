module

public import CatalanCore.GNV.Witness.SeedMinusLRows192
public import CatalanCore.GNV.Witness.SeedMinusLRows216
public import CatalanCore.GNV.Witness.SeedMinusRRows192
public import CatalanCore.GNV.Witness.SeedMinusSData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P2R192

theorem check192 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r213) = RRows192.r192Raw := by
  decide +kernel

theorem check193 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r214) = RRows192.r193Raw := by
  decide +kernel

theorem check194 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r215) = RRows192.r194Raw := by
  decide +kernel

theorem check195 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r216) = RRows192.r195Raw := by
  decide +kernel

theorem check196 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r217) = RRows192.r196Raw := by
  decide +kernel

theorem check197 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r218) = RRows192.r197Raw := by
  decide +kernel

theorem check198 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r219) = RRows192.r198Raw := by
  decide +kernel

theorem check199 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r220) = RRows192.r199Raw := by
  decide +kernel

theorem check200 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r221) = RRows192.r200Raw := by
  decide +kernel

theorem check201 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r222) = RRows192.r201Raw := by
  decide +kernel

theorem check202 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r223) = RRows192.r202Raw := by
  decide +kernel

theorem check203 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r224) = RRows192.r203Raw := by
  decide +kernel

theorem check204 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r225) = RRows192.r204Raw := by
  decide +kernel

theorem check205 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r226) = RRows192.r205Raw := by
  decide +kernel

theorem check206 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r227) = RRows192.r206Raw := by
  decide +kernel

theorem check207 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r228) = RRows192.r207Raw := by
  decide +kernel

theorem check208 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r229) = RRows192.r208Raw := by
  decide +kernel

theorem check209 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r230) = RRows192.r209Raw := by
  decide +kernel

theorem check210 : SData.cols.map (dotCheck (radix ^ 231) LRows216.r231) = RRows192.r210Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P2R192
