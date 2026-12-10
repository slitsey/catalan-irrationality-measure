module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLBandHead
public import CatalanCore.Uniform.Content.Machine.IntEval.PackedLit
public import CatalanCore.Uniform.Root.G239.G239LHeadTab00
public import CatalanCore.Uniform.Root.G239.G239LHeadTab01
public import CatalanCore.Uniform.Root.G239.G239LHeadTab02
public import CatalanCore.Uniform.Root.G239.G239LHeadTab03
public import CatalanCore.Uniform.Root.G239.G239LHeadTab04
public import CatalanCore.Uniform.Root.G239.G239LHeadTab05
public import CatalanCore.Uniform.Root.G239.G239LHeadTab06
public import CatalanCore.Uniform.Root.G239.G239LHeadTab07
public import CatalanCore.Uniform.Root.G239.G239LHeadTab08

/-! # G239 head: table join, head value -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CatalanCore.Uniform.Root.G239

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.BetaLHead
  CatalanCore.Uniform.Content.Generic.UR.IntEval

def g239HeadRat : ℚ := packQ (-30355523311089943608491084625508194687006522733467079351584605981414779338675680458606619287833601539723748696652243096233945299636678863323461383114645538983286842357953898435178946053751) 4913121112211780887371933942280461588664110247285483182411514253246613335629687234391518003556447546879413440488098144426863674255500649485113995911165303219024398496098903136693248000

def g239HeadTable : List ((List ℤ × Pt × Pt) × Option (List (R F))) :=
  g239HeadG00 ++
    g239HeadG01 ++
    g239HeadG02 ++
    g239HeadG03 ++
    g239HeadG04 ++
    g239HeadG05 ++
    g239HeadG06 ++
    g239HeadG07 ++
    g239HeadG08 ++
    g239HeadG09 ++
    g239HeadG10 ++
    g239HeadG11 ++
    g239HeadG12 ++
    g239HeadG13 ++
    g239HeadG14 ++
    g239HeadG15 ++
    g239HeadG16 ++
    g239HeadG17 ++
    g239HeadG18 ++
    g239HeadG19 ++
    g239HeadG20 ++
    g239HeadG21 ++
    g239HeadG22 ++
    g239HeadG23 ++
    g239HeadG24 ++
    g239HeadG25 ++
    g239HeadG26 ++
    g239HeadG27 ++
    g239HeadG28 ++
    g239HeadG29 ++
    g239HeadG30 ++
    g239HeadG31 ++
    g239HeadG32 ++
    g239HeadG33 ++
    g239HeadG34 ++
    g239HeadG35 ++
    g239HeadG36 ++
    g239HeadG37 ++
    g239HeadG38 ++
    g239HeadG39 ++
    g239HeadG40 ++
    g239HeadG41 ++
    g239HeadG42 ++
    g239HeadG43 ++
    g239HeadG44

theorem g239_headTable_ok :
    tbl3Ok (bindNI betaG239 (bodyI betaAIface betaG239 4) 5) g239HeadTable = true := by
  unfold g239HeadTable
  simp only [tbl3Ok_append, g239_headG00_ok, g239_headG01_ok, g239_headG02_ok, g239_headG03_ok, g239_headG04_ok, g239_headG05_ok, g239_headG06_ok, g239_headG07_ok, g239_headG08_ok, g239_headG09_ok, g239_headG10_ok, g239_headG11_ok, g239_headG12_ok, g239_headG13_ok, g239_headG14_ok, g239_headG15_ok, g239_headG16_ok, g239_headG17_ok, g239_headG18_ok, g239_headG19_ok, g239_headG20_ok, g239_headG21_ok, g239_headG22_ok, g239_headG23_ok, g239_headG24_ok, g239_headG25_ok, g239_headG26_ok, g239_headG27_ok, g239_headG28_ok, g239_headG29_ok, g239_headG30_ok, g239_headG31_ok, g239_headG32_ok, g239_headG33_ok, g239_headG34_ok, g239_headG35_ok, g239_headG36_ok, g239_headG37_ok, g239_headG38_ok, g239_headG39_ok, g239_headG40_ok, g239_headG41_ok, g239_headG42_ok, g239_headG43_ok, g239_headG44_ok, Bool.and_self]

theorem g239_headValue :
    (headIMemo betaAIface betaG239 4 5 2 g239HeadTable (Pt.ofRat (1 / 4)) (Pt.ofRat (315 / 4))).map
      (headVal 4 (315 / 4) 4) = some g239HeadRat := by
  decide +kernel

theorem g239_headL :
    guardedAffineValue .direct (guardedAffineEmit (1 / 4) (315 / 4)
      (betaHeadL betaAIface betaG239 4 (315 / 4) 4)) = g239HeadRat :=
  betaHeadL_val_of_memo betaAIface betaG239 4 5 2 g239HeadTable (by norm_num) g239_headTable_ok
    (by norm_num) g239_headValue

#print axioms g239_headL

end CatalanCore.Uniform.Root.G239
