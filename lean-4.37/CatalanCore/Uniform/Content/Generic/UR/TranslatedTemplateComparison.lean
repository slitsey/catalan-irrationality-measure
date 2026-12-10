module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import CatalanCore.Uniform.Content.Generic.UR.ArmHigherUnitClosed
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateFoldImbalance
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateCertificates
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSupport
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprContent
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprNativeRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity

attribute [local irreducible] closedExprQ
private def comparisonShape (M : TranslatedArmMode) (kind : ArmHigherPivotKind) (x : ℚ) : ArmHigherPivotShape :=
  ⟨kind, if kind==.degreeOne then 2 else ⌊(1+armModeRankMove M 1)/x⌋₊+1,
    if kind==.alternating then 2 else if kind==.folded then 2*(⌊2*armModeRankSuffix M/x⌋₊/2) else 0,
    if kind==.degreeOne then 1 else 0⟩

private theorem comparisonIndices (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (kind : ArmHigherPivotKind)
    (x : ℚ) (hx : 0<x) :
    let Q := comparisonShape M kind x
    let K := closedIExprQ [] x (closedPivotK M kind)
    K=(Q.principalPeriods:ℤ) ∧
      closedIExprQ [K] x (closedPivotT M kind)=((Q.principalPeriods+Q.alternatingPeriods:ℕ):ℤ) := by
  have hg := armModeRankMove_nonneg M (hD.2.2.2.2.2 M hM) 1
  have hs := armModeRankSuffix_pos M (hD.2.2.2.2.2 M hM)
  have hc : 0≤(1+armModeRankMove M 1)/x := div_nonneg (by linarith) hx.le
  have hf : 0≤2*armModeRankSuffix M/x := div_nonneg (by positivity) hx.le
  have hC := Int.natCast_floor_eq_floor hc
  have hF := Int.natCast_floor_eq_floor hf
  simp only [div_eq_mul_inv] at hC hF
  cases kind <;>
    simp [comparisonShape,closedPivotK,closedPivotT,closedIExprQ,closedFloor,closedIndex,
      closedInt,closedAffineQ,Coeff.eval,ICoeff.eval,div_eq_mul_inv,←hC,←hF] <;> omega

private theorem comparisonPivot_value
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (x : ℚ) (hx : 0<x) (kind : ArmHigherPivotKind) :
    (closedPivotSyntax D M kind).cont (x:ℝ)=
      (translatedClosedPivotValue D M u x (comparisonShape M kind x):ℝ) := by
  have hI := comparisonIndices D hD M hM kind x hx
  dsimp only at hI
  exact closedPivotSyntax_cont D M u (comparisonShape M kind x) x hx.ne' hI.1
    (by simpa only [hI.1,comparisonShape] using hI.2)

private theorem comparisonAlternating_guard (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (x : ℚ) (hx : 0<x) :
    (Guard.integer (closedFloor 0 (armModeRankMove M 1+1))
      (closedFloor 0 (armModeRankMove M 1+1+2*armModeRankSuffix M)) true).cont [] (x:ℝ) ↔
      ⌊(armModeRankMove M 1+1)/x⌋₊+1<⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1 := by
  have hg := armModeRankMove_nonneg M (hD.2.2.2.2.2 M hM) 1
  have hs := armModeRankSuffix_pos M (hD.2.2.2.2.2 M hM)
  have hc : 0≤(armModeRankMove M 1+1)/x := div_nonneg (by linarith) hx.le
  have hd : 0≤(armModeRankMove M 1+1+2*armModeRankSuffix M)/x := div_nonneg (by linarith) hx.le
  have hC := Int.natCast_floor_eq_floor hc
  have hD' := Int.natCast_floor_eq_floor hd
  simp only [div_eq_mul_inv] at hC hD'
  simp only [Guard.cont,Bool.true_eq,ite_true,closedIExprQ_cast,closedIExprQ,
    closedFloor,closedAffineQ,Coeff.eval,ICoeff.eval,Int.cast_ofNat,zero_mul,
    add_zero,zero_add,one_mul,Int.cast_one,mul_one,div_eq_mul_inv,←hC,←hD']
  omega

private theorem comparisonAlternating_shape (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (x : ℚ) (hx : 0<x)
    (hr : max (armHigherCountedLow D M) (max (2*armModeRankSuffix M) (1/12))<x)
    (ha : ⌊(armModeRankMove M 1+1)/x⌋₊+1<⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1) :
    (⟨.alternating,⌊(armModeRankMove M 1+1)/x⌋₊+1,
      2*((⌊(armModeRankMove M 1+1+2*armModeRankSuffix M)/x⌋₊+1-
        (⌊(armModeRankMove M 1+1)/x⌋₊+1)+1)/2),0⟩:ArmHigherPivotShape)=
      comparisonShape M .alternating x := by
  have hg := armModeRankMove_nonneg M (hD.2.2.2.2.2 M hM) 1
  have hs := armModeRankSuffix_pos M (hD.2.2.2.2.2 M hM)
  have h2 : 2*armModeRankSuffix M<x :=
    (le_max_of_le_right (le_max_left _ _)).trans_lt hr
  have ht := closedRegularAlternating_size (armModeRankMove M 1+1) (armModeRankSuffix M) x
    (by linarith) hs.le hx h2 ha
  simp only [ht,comparisonShape]
  simp [add_comm]

private theorem comparisonFold_floor (es : List GExpr) (a : ℝ) (x : ℝ) :
    a≤es.foldl (fun b E => max b (E.cont x)) a := by
  induction es generalizing a with
  | nil => exact le_rfl
  | cons e es ih => exact (le_max_left a (e.cont x)).trans (ih _)

private theorem comparisonPivotLeaves_cont
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (x : ℚ) (hx : 0<x) (a : ℝ) (ha : (closedDebit D M:ℝ)≤a) :
    (closedPivotLeaves D M u).foldl (fun b E => max b (E.cont (x:ℝ))) a=
      (armHigherPivots D M u x).foldl
        (fun b Q => max b (translatedClosedPivotValue D M u x Q:ℝ)) a := by
  classical
  have hMode := hD.2.2.2.2.2 M hM
  have hm : closedModeGuard D M=true := by simp [closedModeGuard,hMode]
  have hxR : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  let s := armModeRankSuffix M
  let g := armModeRankMove M 1
  let cutoff := max (armHigherCountedLow D M) (max (2*s) (1/12))
  let p := ⌊(g+1)/x⌋₊+1
  let stop := ⌊(g+1+2*s)/x⌋₊+1
  let L := closedLine (closedDebit D M) 0
  let w := closedWindow D M u
  let regular : Guard := .and w (closedAtom (-cutoff) 1 true)
  let alternate : Guard := .integer (closedFloor 0 (g+1)) (closedFloor 0 (g+1+2*s)) true
  let foldGuard : Guard := .and w (.and (closedAtom (-s/9) 1 true) (closedAtom (2*s) (-1) true))
  let esReg : List GExpr := [.choose regular (closedPivotSyntax D M .principal) L] ++
    (if armHigherOrder D==2 then [.choose regular (closedPivotSyntax D M .degreeOne) L,
      .choose (.and regular alternate) (closedPivotSyntax D M .alternating) L] else [])
  let esFold : List GExpr := if armHigherOrder D==2 && D.shifts.contains (1/2) &&
      decide (armModeRankMove M (1/2)≠g) then [.choose foldGuard (closedPivotSyntax D M .folded) L] else []
  let qsReg : List ArmHigherPivotShape := if cutoff<x then [⟨.principal,p,0,0⟩] ++
    (if armHigherOrder D=2 then [⟨.degreeOne,2,0,1⟩] ++
      (if p<stop then [⟨.alternating,p,2*((stop-p+1)/2),0⟩] else []) else []) else []
  let qsFold : List ArmHigherPivotShape := if armHigherOrder D=2 ∧ (1/2:ℚ)∈D.shifts ∧
      armModeRankMove M (1/2)≠g ∧ s/9<x ∧ x<2*s then [⟨.folded,p,2*(⌊2*s/x⌋₊/2),0⟩] else []
  have hChoice (z : Guard) (kind : ArmHigherPivotKind) :
      (GExpr.choose z (closedPivotSyntax D M kind) L).cont (x:ℝ)=
        if z.cont [] (x:ℝ) then (translatedClosedPivotValue D M u x (comparisonShape M kind x):ℝ)
        else (closedDebit D M:ℝ) := by
    change (if z.cont [] (x:ℝ) then (closedPivotSyntax D M kind).cont (x:ℝ) else L.cont (x:ℝ))=_
    rw [comparisonPivot_value D hD M hM u x hx kind]
    simp [L,GExpr.cont,closedLine_cont]
  by_cases hS : armHigherStructuredSupport D
  · have hST : closedStructured D=true := (closedStructured_iff D).mpr hS
    have hEs : closedPivotLeaves D M u=esReg++esFold := by
      simp [closedPivotLeaves,hST,hm,esReg,esFold,regular,alternate,foldGuard,w,L,cutoff,s,g]
    conv_lhs => rw [hEs,List.foldl_append]
    by_cases hEnd : x≤armHigherSupportEnd D M u
    · have heR : (x:ℝ)≤(armHigherSupportEnd D M u:ℝ) := by exact_mod_cast hEnd
      have hReg : regular.cont [] (x:ℝ) ↔ cutoff<x := by
        simp [regular,Guard.cont,w,closedWindow_cont,closedLower_cont,hxR,heR,Rat.cast_lt]
      have hAlt : alternate.cont [] (x:ℝ) ↔ p<stop :=
        comparisonAlternating_guard D hD M hM x hx
      have hFold : foldGuard.cont [] (x:ℝ) ↔ s/9<x ∧ x<2*s := by
        simp [foldGuard,Guard.cont,w,closedWindow_cont,closedLower_cont,closedUpper_cont,
          hxR,heR,Rat.cast_lt,neg_div]
        have hLo : (((s/9:ℚ):ℝ)<(x:ℝ)) ↔ s/9<x := Rat.cast_lt
        have hHi : ((x:ℝ)<((2*s:ℚ):ℝ)) ↔ x<2*s := Rat.cast_lt
        simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using and_congr hLo hHi
      have hQs : armHigherPivots D M u x=qsReg++qsFold := by
        simp [armHigherPivots,hS,armHigherModeGuard,hMode,hx,hEnd,qsReg,qsFold,cutoff,s,g,p,stop]
      conv_rhs => rw [hQs,List.foldl_append]
      have hP : (⟨.principal,p,0,0⟩:ArmHigherPivotShape)=comparisonShape M .principal x := by
        simp [comparisonShape,p,g,add_comm]
      have hDegree : (⟨.degreeOne,2,0,1⟩:ArmHigherPivotShape)=comparisonShape M .degreeOne x := by
        simp [comparisonShape]
      have hF : (⟨.folded,p,2*(⌊2*s/x⌋₊/2),0⟩:ArmHigherPivotShape)=comparisonShape M .folded x := by
        simp [comparisonShape,p,g,s,add_comm]
      have hR : esReg.foldl (fun b E => max b (E.cont (x:ℝ))) a=
          qsReg.foldl (fun b Q => max b (translatedClosedPivotValue D M u x Q:ℝ)) a := by
        by_cases h2 : armHigherOrder D=2 <;> by_cases hr : cutoff<x
        · by_cases hat : p<stop
          · have hA : (⟨.alternating,p,2*((stop-p+1)/2),0⟩:ArmHigherPivotShape)=
                comparisonShape M .alternating x :=
              comparisonAlternating_shape D hD M hM x hx hr hat
            simp [esReg,qsReg,h2,hr,hat,List.foldl_append,hChoice,Guard.cont,hReg,hAlt,hP,hDegree,hA]
          · simp [esReg,qsReg,h2,hr,hat,List.foldl_append,hChoice,Guard.cont,hReg,hAlt,hP,hDegree]
            grind [max_def]
        · simp [esReg,qsReg,h2,hr,List.foldl_append,hChoice,Guard.cont,hReg,hAlt,max_eq_left ha]
        · simp [esReg,qsReg,h2,hr,List.foldl_append,hChoice,hReg,hP]
        · simp [esReg,qsReg,h2,hr,List.foldl_append,hChoice,hReg,max_eq_left ha]
      rw [hR]
      have hFE (b : ℝ) (hb : (closedDebit D M:ℝ)≤b) :
          esFold.foldl (fun c E => max c (E.cont (x:ℝ))) b=
            qsFold.foldl (fun c Q => max c (translatedClosedPivotValue D M u x Q:ℝ)) b := by
        by_cases h2 : armHigherOrder D=2 <;> by_cases hh : (1/2:ℚ)∈D.shifts <;>
          by_cases hmv : armModeRankMove M (1/2)≠g <;> by_cases hBounds : s/9<x ∧ x<2*s
        all_goals simp only [one_div] at hh hmv
        all_goals simp [esFold,qsFold,h2,hh,hmv,hBounds,hChoice,hFold,hF,max_eq_left hb]
      exact hFE _ (ha.trans (hR ▸ comparisonFold_floor esReg a (x:ℝ)))
    · have heR : ¬(x:ℝ)≤(armHigherSupportEnd D M u:ℝ) := by exact_mod_cast hEnd
      have hReg : ¬regular.cont [] (x:ℝ) := by simp [regular,Guard.cont,w,closedWindow_cont,heR]
      have hFold : ¬foldGuard.cont [] (x:ℝ) := by simp [foldGuard,Guard.cont,w,closedWindow_cont,heR]
      have hQs : armHigherPivots D M u x=[] := by simp [armHigherPivots,hEnd]
      rw [hQs]
      by_cases h2 : armHigherOrder D=2 <;> by_cases hh : (1/2:ℚ)∈D.shifts <;>
        by_cases hmv : armModeRankMove M (1/2)≠g
      all_goals simp only [one_div] at hh hmv
      all_goals simp [esReg,esFold,h2,hh,hmv,hChoice,Guard.cont,hReg,hFold,max_eq_left ha]
  · have hST : closedStructured D=false := Bool.eq_false_iff.mpr (fun h => hS ((closedStructured_iff D).mp h))
    simp [closedPivotLeaves,hST,armHigherPivots,hS]


/- Value lemmas of the unit leaf (UNIT-ASSIGNMENT-DESIGN 1.5). -/
private theorem closedLine_Q (a b : ℚ) (env : List ℤ) (x : ℚ) :
    closedExprQ env x (closedLine a b)=a+b*x := by
  simp [closedLine,closedExprQ,Coeff.eval,ICoeff.eval]

private theorem closedZero_Q (env : List ℤ) (x : ℚ) : closedExprQ env x closedZero=0 := by
  simp [closedZero,closedLine_Q]

private theorem closedUnitW_Q (lo c g x : ℚ) (env : List ℤ) :
    closedExprQ env x (closedUnitW lo c (-1) g)=max 0 (min x c-max g (lo-x)) := by
  simp [closedUnitW,closedWidth_Q,closedQWidth,closedExprQ,closedLine_Q]
  try ring_nf

private theorem closedICNeg_Q (c : ℚ) (t : ℤ) (env : List ℤ) (x : ℚ) :
    closedExprQ (t::env) x (closedICLine c (closedICNeg (.index 0)))=c-t*x := by
  simp [closedICLine,closedICNeg,closedExprQ,Coeff.eval,ICoeff.eval]
  try ring

private theorem closedICAddOne_Q (c : ℚ) (t : ℤ) (env : List ℤ) (x : ℚ) :
    closedExprQ (t::env) x (closedICLine c (closedICAddOne (closedICNeg (.index 0))))=
      c+(1-t)*x := by
  simp [closedICLine,closedICAddOne,closedICNeg,closedExprQ,Coeff.eval,ICoeff.eval]
  first | (left; ring) | ring

private theorem closedFloor0_Q (b x : ℚ) (env : List ℤ) :
    closedIExprQ env x (closedFloor 0 b)=⌊b/x⌋ := by
  simp [closedFloor,closedIExprQ,closedAffineQ,Coeff.eval,ICoeff.eval,div_eq_mul_inv]
  try simp

private theorem closedUnitPeriod_Q (H s g x : ℚ) (t : ℤ) (env : List ℤ) :
    closedExprQ (t::env) x (closedUnitPeriodSyntax H s g)=unitPeriodPure H g s x t := by
  unfold closedUnitPeriodSyntax unitPeriodPure unitPeriodOf unitRe unitW0 unitW1 unitO0
    armHigherUnitOverlap
  by_cases ht : t≤0
  · simp [closedExprQ,closedGuardQ,closedIExprQ,closedIndex,closedInt,ICoeff.eval,ht,
      closedSub_Q,closedWidth_Q,closedQWidth,closedUnitReach,closedUnitOverlap,closedUnitW_Q,
      closedICNeg_Q,closedICAddOne_Q,closedLine_Q,closedZero_Q]
    try ring_nf
  · simp [closedExprQ,closedGuardQ,closedIExprQ,closedIndex,closedInt,ICoeff.eval,ht,
      closedSub_Q,closedWidth_Q,closedQWidth,closedUnitReach,closedUnitOverlap,closedUnitW_Q,
      closedICNeg_Q,closedICAddOne_Q,closedLine_Q,closedZero_Q]
    try ring_nf

private theorem closedUnitSyntax_Q (H s g x : ℚ) (hg : 0≤g) (hs : 0≤s) (hx : 0<x) :
    closedExprQ [] x (closedUnitSyntax H s g)=-unitChargePure H g s x := by
  have e1 := Int.natCast_floor_eq_floor (div_nonneg hg hx.le)
  have e2 := Int.natCast_floor_eq_floor (div_nonneg (by linarith : 0≤g+1) hx.le)
  have e3 := Int.natCast_floor_eq_floor (div_nonneg (by linarith : 0≤g+1+2*s) hx.le)
  unfold closedUnitSyntax unitChargePure unitBasePure unitW0
  rw [e1,e2,e3]
  simp [closedExprQ,closedBindQ,closedFloor0_Q,closedUnitPeriod_Q,closedSub_Q,closedLine_Q,
    closedUnitW_Q,min_assoc]
  try ring_nf

open Classical in
private theorem closedUnitLeaves_cont (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M∈D.modes) (u : ℕ) (x : ℚ) (hx : 0<x)
    (a : ℝ) (ha : (closedDebit D M:ℝ)≤a) :
    (closedUnitLeaves D M u).foldl (fun b E => max b (E.cont (x:ℝ))) a=
      if armHigherUnitGuard D M u x then max a (-(armHigherUnitPaperCharge D M u x:ℝ)) else a := by
  have hm := hD.2.2.2.2.2 M hM
  have hMode : closedModeGuard D M=true := by simp [closedModeGuard,hm]
  have hxR : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
  by_cases hS : armHigherStructuredSupport D ∧ armHigherUnitOnly D=true
  · have hPres : closedUnitPresent D M=true := by
      simp [closedUnitPresent,(closedStructured_iff D).mpr hS.1,hS.2,hMode]
    have hGuard : (Guard.and (closedWindow D M u)
        (closedAtom (-armHigherUnitCutoff D M) 1 true)).cont [] (x:ℝ) ↔
        armHigherUnitGuard D M u x := by
      simp only [Guard.cont,closedWindow_cont,closedLower_cont]
      unfold armHigherUnitGuard
      have hmc : armHigherModeGuard D M := hm
      constructor
      · rintro ⟨⟨h0,h1⟩,h2⟩
        exact ⟨hS.1,hS.2,hmc,by exact_mod_cast h0,by exact_mod_cast h1,by exact_mod_cast h2⟩
      · rintro ⟨_,_,_,h0,h1,h2⟩
        exact ⟨⟨by exact_mod_cast h0,by exact_mod_cast h1⟩,by exact_mod_cast h2⟩
    simp only [closedUnitLeaves,hPres,if_true,List.foldl_cons,List.foldl_nil]
    change max a (if (Guard.and (closedWindow D M u)
        (closedAtom (-armHigherUnitCutoff D M) 1 true)).cont [] (x:ℝ) then
      (closedUnitSyntax (armHigherOrder D) (armModeRankSuffix M) (armModeRankMove M 1)).cont (x:ℝ)
      else (closedLine (closedDebit D M) 0).cont (x:ℝ))=_
    by_cases hG : armHigherUnitGuard D M u x
    · rw [if_pos (hGuard.mpr hG),if_pos hG]
      have hSet := unitSetup_of_guard D M u x hG
      have hq := armHigherUnitCharge_eq_paper D hD M hM u x hG
      have hQ := closedUnitSyntax_Q (armHigherOrder D) (armModeRankSuffix M)
        (armModeRankMove M 1) x hSet.hg hSet.hs.le hx
      have hC : (closedUnitSyntax (armHigherOrder D) (armModeRankSuffix M)
          (armModeRankMove M 1)).cont (x:ℝ)=-(armHigherUnitPaperCharge D M u x:ℝ) := by
        rw [← hq]
        exact (closedExprQ_cast _ [] x).trans
          (by rw [hQ]; push_cast; rfl)
      rw [hC]
    · rw [if_neg (fun h => hG (hGuard.mp h)),if_neg hG]
      simp [GExpr.cont,closedLine_cont,max_eq_left ha]
  · have hG : ¬armHigherUnitGuard D M u x := fun h => hS ⟨h.1,h.2.1⟩
    have hPres : closedUnitPresent D M≠true := by
      intro h
      apply hS
      simp only [closedUnitPresent,Bool.and_eq_true] at h
      exact ⟨(closedStructured_iff D).mp h.1.1,h.1.2⟩
    simp [closedUnitLeaves,hPres,hG]

theorem translatedClosedModeTemplate_cont
    (Family : TranslatedPivotFamily) (hPivot : TranslatedClosedPivotIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (u : ℕ) (hu : u ∈ lownerArmUnits D.shifts)
    (x : ℚ) (hx : 0 < x) :
    (translatedClosedModeTemplate D M u).cont (x : ℝ) =
      translatedModeScoreFormula Family D M u x := by
  by_cases hE : closedEntryPresent D M=true
  · by_cases hsmall : x<armModeRankSuffix M/128
    · exact closedNearOrigin_cont Family D hD M hM u hu x hx hE hsmall
    · have hxR : (0:ℝ)<(x:ℝ) := by exact_mod_cast hx
      have hg : ¬(closedAtom (armModeRankSuffix M/128) (-1) true).cont [] (x:ℝ) := by
        intro h
        have ht := (closedUpper_cont (armModeRankSuffix M/128) true [] (x:ℝ)).mp h
        apply hsmall
        exact_mod_cast (show (x:ℝ)<(armModeRankSuffix M/128:ℚ) by simpa using ht)
      have hU : ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u)).cont (x:ℝ)=
          translatedUnitSeed D M u x := by
        rw [GExpr.cont,closedMaxFold_cont]
        change (closedUnitLeaves D M u).foldl (fun b E => max b (E.cont (x:ℝ)))
          ((closedScalar D M u).cont (x:ℝ))=_
        rw [closedScalar_cont D hD M hM u hu (x:ℝ) hxR,
          closedUnitLeaves_cont D hD M hM u x hx _
            (closedDensity_floor D hD M hM u hu (x:ℝ) hxR)]
        unfold translatedUnitSeed
        rfl
      have hRaw : ((closedPivotLeaves D M u).foldl GExpr.max
          ((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u))).cont (x:ℝ)=
          translatedModeScoreFormula Family D M u x := by
        rw [GExpr.cont,closedMaxFold_cont]
        change (closedPivotLeaves D M u).foldl (fun b E => max b (E.cont (x:ℝ)))
          (((closedUnitLeaves D M u).foldl GExpr.max (closedScalar D M u)).cont (x:ℝ))=_
        rw [hU]
        exact (comparisonPivotLeaves_cont D hD M hM u x hx _
          (closedUnitSeed_floor D hD M hM u hu x hx)).trans
          (closedScore_value Family hPivot D hD M hM u hu x hx).symm
      simpa only [translatedClosedModeTemplate,hE,ite_true,GExpr.cont,GExpr.contAt,if_neg hg] using hRaw
  · exact closedNoEntry_cont Family D hD M hM u hu x hx hE

#print axioms translatedClosedModeTemplate_cont


private theorem finalCanonical_idem (D : TranslatedArmDesign) : D.canonical.canonical=D.canonical := by
  change { D.canonical with terms := D.canonical.collectedTerms }=D.canonical
  rw [translatedCanonical_collectedTerms]
  rfl

private theorem finalCanonical_shifts (D : TranslatedArmDesign) : D.canonical.shifts=D.shifts := by
  simp only [TranslatedArmDesign.shifts,translatedCanonical_collectedTerms]

private theorem finalCanonical_class (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    lownerArmClass D.canonical M u=lownerArmClass D M u := by
  simp only [lownerArmClass,finalCanonical_shifts,translatedCanonical_collectedTerms]

private theorem finalCanonical_conductor (D : TranslatedArmDesign) : armConductor D.canonical=armConductor D := by
  simp only [armConductor,finalCanonical_shifts]

private theorem finalCanonical_order (D : TranslatedArmDesign) : armHigherOrder D.canonical=armHigherOrder D := by
  simp only [armHigherOrder,translatedCanonical_collectedTerms]

private theorem finalCanonical_density (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℝ) :
    armHigherDensity D.canonical M (u:ZMod (armConductor D.canonical)) x=
      armHigherDensity D M (u:ZMod (armConductor D)) x := by
  simp only [armHigherDensity,armModeDensity,armModeClassTerms,finalCanonical_class,
    translatedCanonical_collectedTerms,finalCanonical_conductor,armHigherEntryGuard,
    armHigherPolarGuard,armHigherImbalanceGuard,armHigherFoldGuard,armHigherEntry,
    armHigherPolar,armHigherImbalance,armHigherFold,armHigherStructuredSupport,
    armHigherModeGuard,armHigherSupportEnd,armHigherCountedLow,finalCanonical_order,
    finalCanonical_shifts,ZMod.val_natCast,finalCanonical_conductor]

private theorem finalCanonical_debit (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    armHigherDebit D.canonical M=armHigherDebit D M := by
  simp only [armHigherDebit,armCountedDebit,armSimpleCountedError,armSimpleCountedCap,
    armSimpleCountedIndices,armReachedCountedError,armReachedCountedCap,armModeReachedIndices,
    armHigherEntryDebit,armHigherPolarDebit,armHigherImbalanceDebit,armHigherFoldDebit,
    armHigherPivotDebit,armHigherResidualCountError,finalCanonical_order,
    finalCanonical_conductor,finalCanonical_class,armClassWindowError,armCountedWindowError]
  rfl




private theorem closedMinFold_disc_le_start (xs : List GExpr) (A : GExpr) (n p : ℕ) :
    (xs.foldl GExpr.min A).disc n p≤A.disc n p := by
  induction xs generalizing A with
  | nil => exact le_rfl
  | cons E es ih =>
    exact (ih (.min A E)).trans (min_le_left _ _)

private theorem closedMinFold_disc_le_member (xs : List GExpr) (A F : GExpr) (n p : ℕ)
    (hF : F∈xs) : (xs.foldl GExpr.min A).disc n p≤F.disc n p := by
  induction xs generalizing A with
  | nil => simp at hF
  | cons E es ih =>
    rcases List.mem_cons.mp hF with rfl | hF
    · exact (closedMinFold_disc_le_start es (.min A F) n p).trans (min_le_right _ _)
    · exact ih (.min A E) hF

private theorem closedDecoded_disc_le (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (hM : M∈D.modes) (u n p : ℕ) :
    (closedDecoded D u).disc n p≤(closedModeWithOffset D M u).disc n p := by
  have hmem : closedModeWithOffset D M u∈D.modes.map (fun N => closedModeWithOffset D N u) :=
    List.mem_map.mpr ⟨M,hM,rfl⟩
  unfold closedDecoded
  cases he : D.modes.map (fun N => closedModeWithOffset D N u) with
  | nil => simp [he] at hmem
  | cons E es =>
    rw [he] at hmem
    rcases List.mem_cons.mp hmem with h | h
    · rw [h]
      exact closedMinFold_disc_le_start es E n p
    · exact closedMinFold_disc_le_member es E _ n p h

private theorem closedModeWithOffset_disc (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u n p : ℕ) : (closedModeWithOffset D M u).disc n p=
      (translatedClosedModeTemplate D M u).disc n p-(armHigherDebit D M:ℝ) := by
  simp [closedModeWithOffset,GExpr.disc,GExpr.discAt,Coeff.eval,ICoeff.eval,sub_eq_add_neg]


private def ClosedModeContIdentity (Family : TranslatedPivotFamily) : Prop :=
  ∀ (D : TranslatedArmDesign), D.Covers → ∀ M ∈ D.modes,
  ∀ (u : ℕ), u∈lownerArmUnits D.shifts → ∀ (x : ℚ), 0<x →
    (translatedClosedModeTemplate D M u).cont (x:ℝ)=translatedModeScoreFormula Family D M u x

private theorem closedMode_disc_of_cont (Family : TranslatedPivotFamily)
    (hCont : ClosedModeContIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (u : ℕ) (hu : u∈lownerArmUnits D.shifts) (n p : ℕ) (hn : 0<n) (hp : 0<p) :
    (translatedClosedModeTemplate D M u).disc n p=
      (n:ℝ)*translatedModeScoreFormula Family D M u ((p:ℚ)/n) := by
  have hx : (((p:ℚ)/n:ℚ):ℝ)=(p:ℝ)/n := by push_cast; rfl
  have hpq : 0<(p:ℚ)/n := div_pos (by exact_mod_cast hp) (by exact_mod_cast hn)
  have h := closedExpr_scaled _ (closedMode_sites D M u) [] n p hn
  change (translatedClosedModeTemplate D M u).disc n p=
    (n:ℝ)*(translatedClosedModeTemplate D M u).cont ((p:ℝ)/n) at h
  rw [←hx,hCont D hD M hM u hu _ hpq] at h
  exact h

private theorem finalCanonical_counted (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    translatedCountedTemplate D.canonical M u=translatedCountedTemplate D M u := by
  simp only [translatedCountedTemplate,armModeClassTerms,ZMod.val_natCast,translatedCanonical_collectedTerms,
    finalCanonical_conductor,finalCanonical_class]
  all_goals congr! <;> first | exact Subsingleton.elim _ _ | (funext a b; exact (ite_eq_ite _ a b).mpr trivial)

private theorem finalCanonical_mode (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    translatedClosedModeTemplate D.canonical M u=translatedClosedModeTemplate D M u := by
  have hTag (kind : ArmHigherPivotKind) (slot : ℕ) :
      closedTagSyntax D.canonical M kind slot=closedTagSyntax D M kind slot := by
    simp only [closedTagSyntax,finalCanonical_shifts]
  have hPivot (kind : ArmHigherPivotKind) :
      closedPivotSyntax D.canonical M kind=closedPivotSyntax D M kind := by
    simp only [closedPivotSyntax,hTag,closedDebit,finalCanonical_order,finalCanonical_shifts]
  have hStructured : closedStructured D.canonical=closedStructured D := by
    simp only [closedStructured,armHigherStructuredSupport,finalCanonical_order,
      translatedCanonical_collectedTerms]
    all_goals congr! <;> exact Subsingleton.elim _ _
  have hGuard : closedModeGuard D.canonical M=closedModeGuard D M := by
    simp only [closedModeGuard,finalCanonical_shifts]
  have hEntry : closedEntryPresent D.canonical M=closedEntryPresent D M := by
    simp only [closedEntryPresent,finalCanonical_order,hGuard]
  have hWindow (v : ℕ) : closedWindow D.canonical M v=closedWindow D M v := by
    simp only [closedWindow,armHigherSupportEnd,finalCanonical_class]
  have hLow : armHigherCountedLow D.canonical M=armHigherCountedLow D M := by
    simp only [armHigherCountedLow,finalCanonical_shifts]
  have hScalar : closedScalar D.canonical M u=closedScalar D M u := by
    simp only [closedScalar,ZMod.val_natCast,finalCanonical_conductor,hEntry,hWindow,hStructured,hGuard,
      closedDebit,finalCanonical_order,finalCanonical_shifts,closedPolar,
      translatedImbalanceExpr,translatedEntryExpr,translatedFoldExpr,hLow,finalCanonical_counted]
    all_goals congr! <;> first | exact Subsingleton.elim _ _ | (funext a b; exact (ite_eq_ite _ a b).mpr trivial)
  have hULeaves : closedUnitLeaves D.canonical M u=closedUnitLeaves D M u := by
    simp only [closedUnitLeaves,closedUnitPresent,armHigherUnitOnly,armHigherUnitCutoff,
      hStructured,hGuard,hWindow,hLow,closedDebit,finalCanonical_order,finalCanonical_shifts]
    all_goals congr! <;> first | exact Subsingleton.elim _ _ | (funext a b; exact (ite_eq_ite _ a b).mpr trivial)
  simp only [translatedClosedModeTemplate,hEntry,hScalar,hULeaves,closedPivotLeaves,
    hStructured,hGuard,closedDebit,finalCanonical_order,hWindow,hLow,hPivot,finalCanonical_shifts]
  all_goals congr! <;> first | exact Subsingleton.elim _ _ | (funext a b; exact (ite_eq_ite _ a b).mpr trivial)

private theorem closedTemplate_disc_of_cont (Family : TranslatedPivotFamily)
    (hCont : ClosedModeContIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers) (M : TranslatedArmMode) (hM : M∈D.modes)
    (n p : ℕ) (hn : 0<n) (hp : p.Prime)
    (hu : p%armConductor D∈lownerArmUnits D.shifts) :
    (translatedClosedTemplate D.compile (p%armConductor D)).disc n p≤
      (n:ℝ)*translatedModeScoreFormula Family D M (p%armConductor D) ((p:ℚ)/n)-
        (armHigherDebit D M:ℝ) := by
  unfold translatedClosedTemplate
  rw [translatedDesignOfPoint?_compile D hD]
  have hMin := closedDecoded_disc_le D.canonical M hM (p%armConductor D) n p
  have hMode := closedMode_disc_of_cont Family hCont D hD M hM _ hu n p hn hp.pos
  rw [closedModeWithOffset_disc,finalCanonical_mode,finalCanonical_debit,hMode] at hMin
  simpa [GExpr.disc,GExpr.discAt,closedZero,closedLine,Coeff.eval,ICoeff.eval] using hMin

#print axioms closedTemplate_disc_of_cont

theorem translatedClosedModeTemplate_disc
    (Family : TranslatedPivotFamily) (hPivot : TranslatedClosedPivotIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (u : ℕ) (hu : u ∈ lownerArmUnits D.shifts)
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) :
    (translatedClosedModeTemplate D M u).disc n p =
      (n : ℝ)*translatedModeScoreFormula Family D M u ((p : ℚ)/n) :=
  closedMode_disc_of_cont Family (translatedClosedModeTemplate_cont Family hPivot)
    D hD M hM u hu n p hn hp

theorem translatedClosedTemplate_disc
    (Family : TranslatedPivotFamily) (hPivot : TranslatedClosedPivotIdentity Family)
    (D : TranslatedArmDesign) (hD : D.Covers)
    (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (n p : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hu : p % armConductor D ∈ lownerArmUnits D.shifts) :
    (translatedClosedTemplate D.compile (p % armConductor D)).disc n p ≤
      (n : ℝ)*translatedModeScoreFormula Family D M (p % armConductor D) ((p : ℚ)/n) -
        (armHigherDebit D M : ℝ) :=
  closedTemplate_disc_of_cont Family (translatedClosedModeTemplate_cont Family hPivot)
    D hD M hM n p hn hp hu

#print axioms translatedClosedModeTemplate_disc
#print axioms translatedClosedTemplate_disc

end CatalanCore.Uniform.Content.Generic.UR
