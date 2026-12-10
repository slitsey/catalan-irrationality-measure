module

public import CatalanCore.GNV.Witness.SeedMinusLRows168
public import CatalanCore.GNV.Witness.SeedMinusLRows192
public import CatalanCore.GNV.Witness.SeedMinusRRows168
public import CatalanCore.GNV.Witness.SeedMinusSData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P2R168

theorem check168 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r189) = RRows168.r168Raw := by
  decide +kernel

theorem check169 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r190) = RRows168.r169Raw := by
  decide +kernel

theorem check170 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r191) = RRows168.r170Raw := by
  decide +kernel

theorem check171 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r192) = RRows168.r171Raw := by
  decide +kernel

theorem check172 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r193) = RRows168.r172Raw := by
  decide +kernel

theorem check173 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r194) = RRows168.r173Raw := by
  decide +kernel

theorem check174 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r195) = RRows168.r174Raw := by
  decide +kernel

theorem check175 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r196) = RRows168.r175Raw := by
  decide +kernel

theorem check176 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r197) = RRows168.r176Raw := by
  decide +kernel

theorem check177 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r198) = RRows168.r177Raw := by
  decide +kernel

theorem check178 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r199) = RRows168.r178Raw := by
  decide +kernel

theorem check179 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r200) = RRows168.r179Raw := by
  decide +kernel

theorem check180 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r201) = RRows168.r180Raw := by
  decide +kernel

theorem check181 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r202) = RRows168.r181Raw := by
  decide +kernel

theorem check182 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r203) = RRows168.r182Raw := by
  decide +kernel

theorem check183 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r204) = RRows168.r183Raw := by
  decide +kernel

theorem check184 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r205) = RRows168.r184Raw := by
  decide +kernel

theorem check185 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r206) = RRows168.r185Raw := by
  decide +kernel

theorem check186 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r207) = RRows168.r186Raw := by
  decide +kernel

theorem check187 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r208) = RRows168.r187Raw := by
  decide +kernel

theorem check188 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r209) = RRows168.r188Raw := by
  decide +kernel

theorem check189 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r210) = RRows168.r189Raw := by
  decide +kernel

theorem check190 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r211) = RRows168.r190Raw := by
  decide +kernel

theorem check191 : SData.cols.map (dotCheck (radix ^ 231) LRows192.r212) = RRows168.r191Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P2R168
