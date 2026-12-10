module

public import CatalanCore.GNV.Witness.SeedMinusLRows144
public import CatalanCore.GNV.Witness.SeedMinusLRows168
public import CatalanCore.GNV.Witness.SeedMinusRRows144
public import CatalanCore.GNV.Witness.SeedMinusSData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P2R144

theorem check144 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r165) = RRows144.r144Raw := by
  decide +kernel

theorem check145 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r166) = RRows144.r145Raw := by
  decide +kernel

theorem check146 : SData.cols.map (dotCheck (radix ^ 231) LRows144.r167) = RRows144.r146Raw := by
  decide +kernel

theorem check147 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r168) = RRows144.r147Raw := by
  decide +kernel

theorem check148 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r169) = RRows144.r148Raw := by
  decide +kernel

theorem check149 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r170) = RRows144.r149Raw := by
  decide +kernel

theorem check150 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r171) = RRows144.r150Raw := by
  decide +kernel

theorem check151 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r172) = RRows144.r151Raw := by
  decide +kernel

theorem check152 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r173) = RRows144.r152Raw := by
  decide +kernel

theorem check153 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r174) = RRows144.r153Raw := by
  decide +kernel

theorem check154 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r175) = RRows144.r154Raw := by
  decide +kernel

theorem check155 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r176) = RRows144.r155Raw := by
  decide +kernel

theorem check156 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r177) = RRows144.r156Raw := by
  decide +kernel

theorem check157 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r178) = RRows144.r157Raw := by
  decide +kernel

theorem check158 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r179) = RRows144.r158Raw := by
  decide +kernel

theorem check159 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r180) = RRows144.r159Raw := by
  decide +kernel

theorem check160 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r181) = RRows144.r160Raw := by
  decide +kernel

theorem check161 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r182) = RRows144.r161Raw := by
  decide +kernel

theorem check162 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r183) = RRows144.r162Raw := by
  decide +kernel

theorem check163 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r184) = RRows144.r163Raw := by
  decide +kernel

theorem check164 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r185) = RRows144.r164Raw := by
  decide +kernel

theorem check165 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r186) = RRows144.r165Raw := by
  decide +kernel

theorem check166 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r187) = RRows144.r166Raw := by
  decide +kernel

theorem check167 : SData.cols.map (dotCheck (radix ^ 231) LRows168.r188) = RRows144.r167Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P2R144
