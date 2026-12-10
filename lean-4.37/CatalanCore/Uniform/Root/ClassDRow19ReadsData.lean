module
public import CatalanCore.Uniform.Root.ClassDRow19
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
public import CatalanMeasure.CellCert.RawInts
import all CatalanCore.Uniform.Root.ClassDRow19
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
import all CatalanCore.Uniform.Content.Generic.UR.LownerReachedDepth
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmHigher
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

deriving instance DecidableEq for LownerArmSide, LownerDigit, LownerHurwitzTerm

def r19DD : TranslatedArmDesign := (classDRow19Design 1).canonical
def r19MM : TranslatedArmMode := ⟨13/213, [(1, 1600/35571)]⟩
def r19AA : LownerArmClass := lownerArmClass r19DD r19MM 1
def r19HH : List LownerPoleHead := r19AA.heads.map fun h => (⟨h.label, h.phase, h.move⟩ : LownerPoleHead)
def r19TT : List RootAtom := r19HH.map fun head => head.reachTest r19AA.upper
def r19IDX : List LownerFormulaIndex := lownerLiveIndices r19AA.lowerEnd r19AA.upperEnd r19AA.cuts r19TT
def r19GRP : List (List Bool × List LownerFormulaIndex) := lownerReachGroups r19IDX
def r19REACHED : List ℕ := lownerReachedLabels r19HH (r19GRP.getD 0 ([], [])).1
def r19DEPTH : ℕ := lownerReachedDepth r19AA.terms r19REACHED
def r19VIEWS : List LownerFormulaIndex := (r19GRP.getD 0 ([], [])).2.map fun index =>
  { index with groups := lownerReachedCutView index.groups [0, 1] r19REACHED }
def r19SRC : List (LownerHurwitzTerm × Array LownerDigit) :=
  lownerDepthPrefixes r19AA.prefixes r19REACHED r19DEPTH
def r19KEYS : List LownerArmReadKey :=
  (r19VIEWS.flatMap fun i => i.groups.windows.map (fun w => lownerWindowKey i r19REACHED r19SRC w)).eraseDups

def r19KeysG0 : List LownerArmReadKey := [
⟨1,1,[(raw_ints% [0]).headD 0],1⟩,
⟨0,1,[(raw_ints% [0]).headD 0],1⟩,
⟨0,1,[(raw_ints% [1]).headD 0],0⟩,
⟨0,0,[(raw_ints% [1]).headD 0],0⟩,
⟨1,2,[(raw_ints% [0]).headD 0],1⟩,
⟨1,1,[(raw_ints% [1]).headD 0],0⟩,
⟨2,2,[(raw_ints% [0]).headD 0],1⟩,
⟨1,2,[(raw_ints% [1]).headD 0],0⟩,
⟨2,3,[(raw_ints% [0]).headD 0],1⟩,
⟨2,2,[(raw_ints% [1]).headD 0],0⟩
]
def r19KeysG1 : List LownerArmReadKey := [
⟨3,3,[(raw_ints% [0]).headD 0],1⟩,
⟨2,3,[(raw_ints% [1]).headD 0],0⟩,
⟨3,4,[(raw_ints% [0]).headD 0],1⟩,
⟨3,3,[(raw_ints% [1]).headD 0],0⟩,
⟨4,4,[(raw_ints% [0]).headD 0],1⟩,
⟨3,4,[(raw_ints% [1]).headD 0],0⟩,
⟨4,5,[(raw_ints% [0]).headD 0],1⟩,
⟨4,4,[(raw_ints% [1]).headD 0],0⟩,
⟨5,5,[(raw_ints% [0]).headD 0],1⟩,
⟨4,5,[(raw_ints% [1]).headD 0],0⟩
]
def r19KeysG2 : List LownerArmReadKey := [
⟨5,6,[(raw_ints% [0]).headD 0],1⟩,
⟨5,5,[(raw_ints% [1]).headD 0],0⟩,
⟨6,6,[(raw_ints% [0]).headD 0],1⟩,
⟨5,6,[(raw_ints% [1]).headD 0],0⟩,
⟨6,7,[(raw_ints% [0]).headD 0],1⟩,
⟨6,7,[(raw_ints% [1]).headD 0],0⟩,
⟨6,6,[(raw_ints% [1]).headD 0],0⟩,
⟨7,7,[(raw_ints% [0]).headD 0],1⟩,
⟨7,8,[(raw_ints% [0]).headD 0],1⟩,
⟨7,8,[(raw_ints% [1]).headD 0],0⟩
]
def r19KeysG3 : List LownerArmReadKey := [
⟨7,7,[(raw_ints% [1]).headD 0],0⟩,
⟨8,8,[(raw_ints% [0]).headD 0],1⟩,
⟨8,9,[(raw_ints% [0]).headD 0],1⟩,
⟨8,9,[(raw_ints% [1]).headD 0],0⟩,
⟨8,8,[(raw_ints% [1]).headD 0],0⟩,
⟨7,9,[(raw_ints% [1]).headD 0],0⟩,
⟨8,10,[(raw_ints% [0]).headD 0],1⟩,
⟨9,10,[(raw_ints% [0]).headD 0],1⟩,
⟨9,10,[(raw_ints% [1]).headD 0],0⟩,
⟨8,10,[(raw_ints% [1]).headD 0],0⟩
]
def r19KeysG4 : List LownerArmReadKey := [
⟨9,11,[(raw_ints% [0]).headD 0],1⟩,
⟨10,11,[(raw_ints% [0]).headD 0],1⟩,
⟨10,11,[(raw_ints% [1]).headD 0],0⟩,
⟨9,11,[(raw_ints% [1]).headD 0],0⟩,
⟨10,12,[(raw_ints% [0]).headD 0],1⟩,
⟨11,12,[(raw_ints% [0]).headD 0],1⟩,
⟨11,12,[(raw_ints% [1]).headD 0],0⟩,
⟨10,12,[(raw_ints% [1]).headD 0],0⟩,
⟨11,13,[(raw_ints% [0]).headD 0],1⟩,
⟨12,13,[(raw_ints% [0]).headD 0],1⟩
]
def r19KeysG5 : List LownerArmReadKey := [
⟨12,13,[(raw_ints% [1]).headD 0],0⟩,
⟨11,13,[(raw_ints% [1]).headD 0],0⟩,
⟨12,14,[(raw_ints% [0]).headD 0],1⟩,
⟨12,14,[(raw_ints% [1]).headD 0],0⟩,
⟨13,14,[(raw_ints% [0]).headD 0],1⟩,
⟨13,15,[(raw_ints% [0]).headD 0],1⟩,
⟨13,15,[(raw_ints% [1]).headD 0],0⟩,
⟨13,14,[(raw_ints% [1]).headD 0],0⟩,
⟨14,15,[(raw_ints% [0]).headD 0],1⟩,
⟨14,16,[(raw_ints% [0]).headD 0],1⟩
]
def r19KeysG6 : List LownerArmReadKey := [
⟨14,16,[(raw_ints% [1]).headD 0],0⟩,
⟨14,15,[(raw_ints% [1]).headD 0],0⟩,
⟨15,16,[(raw_ints% [0]).headD 0],1⟩,
⟨15,17,[(raw_ints% [0]).headD 0],1⟩,
⟨15,17,[(raw_ints% [1]).headD 0],0⟩,
⟨15,16,[(raw_ints% [1]).headD 0],0⟩,
⟨16,17,[(raw_ints% [0]).headD 0],1⟩,
⟨16,18,[(raw_ints% [0]).headD 0],1⟩,
⟨16,18,[(raw_ints% [1]).headD 0],0⟩,
⟨16,17,[(raw_ints% [1]).headD 0],0⟩]
def r19Keys : List LownerArmReadKey :=
  r19KeysG0 ++ r19KeysG1 ++ r19KeysG2 ++ r19KeysG3 ++ r19KeysG4 ++ r19KeysG5 ++ r19KeysG6
def r19Src : List (LownerHurwitzTerm × Array LownerDigit) := [
(⟨2,(Rat.divInt ((raw_ints% [1]).headD 0) ((raw_ints% [1]).headD 0)),3,(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0))⟩,#[⟨(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [0]).headD 0) ((raw_ints% [1]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [2]).headD 0) ((raw_ints% [1]).headD 0)),(Rat.divInt ((raw_ints% [-6]).headD 0) ((raw_ints% [1]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [9]).headD 0) ((raw_ints% [4]).headD 0)),(Rat.divInt ((raw_ints% [-51]).headD 0) ((raw_ints% [8]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [251]).headD 0) ((raw_ints% [108]).headD 0)),(Rat.divInt ((raw_ints% [-1393]).headD 0) ((raw_ints% [216]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [2035]).headD 0) ((raw_ints% [864]).headD 0)),(Rat.divInt ((raw_ints% [-22369]).headD 0) ((raw_ints% [3456]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [256103]).headD 0) ((raw_ints% [108000]).headD 0)),(Rat.divInt ((raw_ints% [-14001361]).headD 0) ((raw_ints% [2160000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [28567]).headD 0) ((raw_ints% [12000]).headD 0)),(Rat.divInt ((raw_ints% [-14011361]).headD 0) ((raw_ints% [2160000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [9822481]).headD 0) ((raw_ints% [4116000]).headD 0)),(Rat.divInt ((raw_ints% [-33654237761]).headD 0) ((raw_ints% [5186160000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [78708473]).headD 0) ((raw_ints% [32928000]).headD 0)),(Rat.divInt ((raw_ints% [-538589354801]).headD 0) ((raw_ints% [82978560000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [19148110939]).headD 0) ((raw_ints% [8001504000]).headD 0)),(Rat.divInt ((raw_ints% [-43631884298881]).headD 0) ((raw_ints% [6721263360000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [19164113947]).headD 0) ((raw_ints% [8001504000]).headD 0)),(Rat.divInt ((raw_ints% [-43635917056897]).headD 0) ((raw_ints% [6721263360000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [25523438671457]).headD 0) ((raw_ints% [10650001824000]).headD 0)),(Rat.divInt ((raw_ints% [-638913789210188977]).headD 0) ((raw_ints% [98406016853760000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [25535765062457]).headD 0) ((raw_ints% [10650001824000]).headD 0)),(Rat.divInt ((raw_ints% [-638942263173398977]).headD 0) ((raw_ints% [98406016853760000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [56123375845866029]).headD 0) ((raw_ints% [23398054007328000]).headD 0)),(Rat.divInt ((raw_ints% [-18249420414596570742097]).headD 0) ((raw_ints% [2810574247360239360000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [56140429821090029]).headD 0) ((raw_ints% [23398054007328000]).headD 0)),(Rat.divInt ((raw_ints% [-18249859383918836502097]).headD 0) ((raw_ints% [2810574247360239360000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [56154295334575853]).headD 0) ((raw_ints% [23398054007328000]).headD 0)),(Rat.divInt ((raw_ints% [-18250192489014819937873]).headD 0) ((raw_ints% [2810574247360239360000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [449325761325072949]).headD 0) ((raw_ints% [187184432058624000]).headD 0)),(Rat.divInt ((raw_ints% [-292007196876357275606593]).headD 0) ((raw_ints% [44969187957763829760000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [2207911834254200646437]).headD 0) ((raw_ints% [919637114704019712000]).headD 0)),(Rat.divInt ((raw_ints% [-24389002905437982598916813953]).headD 0) ((raw_ints% [3755871547420392825384960000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [245358578943756786493]).headD 0) ((raw_ints% [102181901633779968000]).headD 0)),(Rat.divInt ((raw_ints% [-24389217575736760627770573953]).headD 0) ((raw_ints% [3755871547420392825384960000]).headD 0))⟩,⟨(Rat.divInt ((raw_ints% [1683118856778495358491487]).headD 0) ((raw_ints% [700865663306096800512000]).headD 0)),(Rat.divInt ((raw_ints% [-3178449758916874904128641277888913]).headD 0) ((raw_ints% [489468935931373013396993372160000]).headD 0))⟩])]

theorem r19Keys_eq : r19KEYS = r19Keys := by decide +kernel
theorem r19Src_eq : r19SRC = r19Src := by decide +kernel
end CatalanCore.Uniform.ClassD
