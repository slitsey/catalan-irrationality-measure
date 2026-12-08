module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport
public import Mathlib.Data.List.Forall2
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineRawWindow
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL LownerAffinePoly
private def au_rawLevels (cs : List LownerArmWindowCount) : List ℚ :=
  0::cs.flatMap (fun c => c.columns.level.toList++c.rows.level.toList)

private structure AUWindowCongruence (g : ℚ → ℚ) (levels : List ℚ)
    (c d : LownerArmWindowCount) : Prop where
  weight : c.weight=d.weight
  column_length : c.columns.moments.length=d.columns.moments.length
  row_length : c.rows.moments.length=d.rows.moments.length
  column_level : d.columns.level=c.columns.level.map g
  row_level : d.rows.level=c.rows.level.map g
  restricted : ∀ z∈levels, c.restricted z=d.restricted (g z)
  column_inf : d.columns.levelInf=c.columns.levelInf
  row_inf : d.rows.levelInf=c.rows.levelInf
  column_heldInf : d.columns.heldInf=c.columns.heldInf
  row_heldInf : d.rows.heldInf=c.rows.heldInf
  paired : c.paired=d.paired

private theorem au_any_congr {α β : Type*} (f : α → Bool) (g : β → Bool) (cs : List α) (ds : List β)
    (h : List.Forall₂ (fun c d => f c=g d) cs ds) : cs.any f=ds.any g := by
  induction h with
  | nil => rfl
  | cons hcd _ ih => simp only [List.any_cons,hcd,ih]

private theorem au_weighted_congr (debit : ℚ) (cs ds : List LownerArmWindowCount)
    (f g : LownerArmWindowCount → ℕ)
    (h : List.Forall₂ (fun c d => c.weight=d.weight ∧ f c=g d) cs ds) :
    lownerArmWeighted debit cs f=lownerArmWeighted debit ds g := by
  unfold lownerArmWeighted
  refine List.rel_foldl (P := Eq) ?_ rfl h
  intro a b hab c d hcd
  subst b
  dsimp only
  rw [hcd.1,hcd.2]

private theorem au_rawLevels_congr (g : ℚ → ℚ) (levels : List ℚ)
    (cs ds : List LownerArmWindowCount)
    (h : List.Forall₂ (AUWindowCongruence g levels) cs ds) (hg : g 0=0) :
    au_rawLevels ds=(au_rawLevels cs).map g := by
  have htail : ds.flatMap (fun c => c.columns.level.toList++c.rows.level.toList)=
      (cs.flatMap (fun c => c.columns.level.toList++c.rows.level.toList)).map g := by
    induction h with
    | nil => rfl
    | @cons c d cs ds hcd htail ih =>
      simp only [List.flatMap_cons,hcd.column_level,hcd.row_level,Option.toList_map,List.map_append,ih]
  simp only [au_rawLevels,List.map_cons,hg,htail]

private theorem au_candidateForms_congr (debit : ℚ) (cs ds : List LownerArmWindowCount)
    (g : ℚ → ℚ) (hg : g 0=0)
    (h : List.Forall₂ (AUWindowCongruence g (au_rawLevels cs)) cs ds)
    (hEq : ∀ a∈au_rawLevels cs, ∀ b∈au_rawLevels cs, a=b ↔ g a=g b) :
    lownerArmCandidateForms debit cs=lownerArmCandidateForms debit ds := by
  have hFirst : lownerArmWeighted debit cs (fun c => c.columns.moments.length+c.rows.moments.length)=
      lownerArmWeighted debit ds (fun c => c.columns.moments.length+c.rows.moments.length) := by
    apply au_weighted_congr
    exact h.imp (fun c d hcd => ⟨hcd.weight,by rw [hcd.column_length,hcd.row_length]⟩)
  have hValues (z : ℚ) (hz : z∈au_rawLevels cs) :
      lownerArmWeighted debit cs (fun c => 2*c.restricted z)=
        lownerArmWeighted debit ds (fun c => 2*c.restricted (g z)) := by
    apply au_weighted_congr
    exact h.imp (fun c d hcd => ⟨hcd.weight,by rw [hcd.restricted z hz]⟩)
  have hInfCond : cs.any (fun c => c.columns.levelInf||c.rows.levelInf)=
      ds.any (fun c => c.columns.levelInf||c.rows.levelInf) :=
    au_any_congr _ _ cs ds (h.imp (fun c d hcd => by rw [hcd.column_inf,hcd.row_inf]))
  have hInfForm : lownerArmWeighted debit cs (fun c => 2*c.restrictedInf)=
      lownerArmWeighted debit ds (fun c => 2*c.restrictedInf) := by
    apply au_weighted_congr
    exact h.imp (fun c d hcd => ⟨hcd.weight,by
      simp only [LownerArmWindowCount.restrictedInf,hcd.column_heldInf,hcd.row_heldInf,hcd.paired]⟩)
  have hForms := au_dedup_image_congr (au_rawLevels cs) id g
    (fun z => lownerArmWeighted debit cs (fun c => 2*c.restricted z))
    (fun z => lownerArmWeighted debit ds (fun c => 2*c.restricted z)) hEq hValues
  simp only [List.map_id] at hForms
  rw [← au_rawLevels_congr g (au_rawLevels cs) cs ds h hg] at hForms
  dsimp only [au_rawLevels] at hForms
  unfold lownerArmCandidateForms
  dsimp only
  rw [hFirst,hForms,hInfCond,hInfForm]

#print axioms au_candidateForms_congr

private theorem au_ofFn_getD_map {α β : Type*} (xs : List α) (n : ℕ)
    (hn : xs.length=n) (f : α → β) (z : α) :
    List.ofFn (fun i : Fin n => f (xs[i.val]?.getD z))=xs.map f := by
  subst n
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hb : k<xs.length := by simpa using hk'
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem?_eq_getElem hb,Option.getD_some]

private theorem au_core_entry (F : LownerJointFrame Normal)
    (i : Fin F.rows.length) (j : Fin F.columns.length) :
    au_core (au_border F) i j=au_poly (((F.rows.get i).entries[j.val]?).getD 0) := by
  simp [au_core,au_border,i.isLt,j.isLt]

private theorem au_col_mass (F : LownerJointFrame Normal) (j : Fin F.columns.length) :
    au_bottomMass (au_border F) j=au_poly (F.columns.get j).1 := by
  simp [au_bottomMass,au_border,j.isLt]
private theorem au_col_value (F : LownerJointFrame Normal) (j : Fin F.columns.length) :
    au_bottomValue (au_border F) j=au_poly (F.columns.get j).2 := by
  simp [au_bottomValue,au_border,j.isLt]
private theorem au_row_mass (F : LownerJointFrame Normal) (i : Fin F.rows.length) :
    au_bottomMass (au_border F).transpose i=au_poly (F.rows.get i).load.1 := by
  simp [au_bottomMass,au_border,i.isLt]
private theorem au_row_value (F : LownerJointFrame Normal) (i : Fin F.rows.length) :
    au_bottomValue (au_border F).transpose i=au_poly (F.rows.get i).load.2 := by
  simp [au_bottomValue,au_border,i.isLt]

private theorem au_border_frame (F : LownerJointFrame Normal)
    (hWF : ∀ row∈F.rows, row.entries.length=F.columns.length) (T : ℚ) :
    lownerJointFrameOfMatrix
      ((au_core (au_border F)).map (Polynomial.evalRingHom T))
      (fun i => (((au_bottomMass (au_border F).transpose i).eval T),
        ((au_bottomValue (au_border F).transpose i).eval T)))
      (fun j => (((au_bottomMass (au_border F) j).eval T),
        ((au_bottomValue (au_border F) j).eval T)))=
    F.mapValues (fun p => (au_poly p).eval T) := by
  unfold lownerJointFrameOfMatrix LownerJointFrame.mapValues
  dsimp only [pairMap]
  apply congrArg₂ LownerJointFrame.mk
  · change (List.ofFn fun j =>
      (((au_bottomMass (au_border F) j).eval T),((au_bottomValue (au_border F) j).eval T)))=
      F.columns.map (fun p => ((au_poly p.1).eval T,(au_poly p.2).eval T))
    have he := au_ofFn_getD_map F.columns F.columns.length rfl
      (fun p : Normal × Normal => ((au_poly p.1).eval T,(au_poly p.2).eval T)) (0,0)
    rw [← he]
    congr 1
    funext j
    rw [au_col_mass,au_col_value]
    rw [List.getElem?_eq_getElem j.isLt]
    rfl
  · have he := au_ofFn_getD_map F.rows F.rows.length rfl
      (LownerJointRow.mapValues (fun p => (au_poly p).eval T)) ⟨(0,0),[]⟩
    rw [← he]
    congr 1
    funext i
    rw [au_row_mass,au_row_value,List.getElem?_eq_getElem i.isLt]
    dsimp only [Option.getD_some,LownerJointRow.mapValues,pairMap]
    apply congrArg₂ LownerJointRow.mk rfl
    have hw := hWF (F.rows.get i) (List.get_mem _ _)
    have hd := au_ofFn_getD_map (F.rows.get i).entries F.columns.length hw (fun p => (au_poly p).eval T) 0
    convert hd using 1
    congr 1
    funext j
    simp only [Matrix.map_apply,Polynomial.coe_evalRingHom,au_core_entry]

private theorem au_rawFrame_WF (a : LownerAffineClass) (i : LownerFormulaIndex) (w : LownerFormulaWindow) :
    ∀ row∈(affineRawWindowFrame a i w).rows,
      row.entries.length=(affineRawWindowFrame a i w).columns.length := by
  intro row hr
  unfold affineRawWindowFrame at hr ⊢
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  simp only [List.length_map]

#print axioms au_border_frame
#print axioms au_rawFrame_WF

private theorem au_live_upper_floor (lo hi U : ℚ) (hlo : 0<lo) (hU : 0<U)
    (band : LownerIndexBand) (hBand : LownerBandWithin lo hi band) (k : ℤ)
    (hk : k ∈ (LownerCutSource.mk 1 0 U).liveFloors
      band.interval.lower.toRat band.interval.upper.toRat) :
    k < (⌈U/lo⌉₊ : ℤ) := by
  have ha : 0<band.interval.lower.toRat := hlo.trans_le hBand.lower
  have hab : band.interval.lower.toRat<band.interval.upper.toRat :=
    (RootFraction.toRat_lt _ _ hBand.valid.1 hBand.valid.2).mp hBand.live
  obtain ⟨x,hx,hx',hf⟩ := (LownerCutSource.mem_liveFloors _ ha hab k).mp hk
  have hlx : lo<x := hBand.lower.trans_lt hx
  have hFloor : (k:ℚ)≤U/x := by
    have h := Int.floor_le (U/x)
    simp only [zero_add] at hf
    rw [← hf]
    exact h
  have hq : (k:ℚ)<(⌈U/lo⌉₊ : ℚ) :=
    (hFloor.trans_lt (div_lt_div_of_pos_left hU hlo hlx)).trans_le (Nat.le_ceil _)
  exact_mod_cast hq

private theorem au_floor_tail_preserve (B : ℤ) (source : LownerCutSource)
    (state out : LownerIndexBand × List ℤ)
    (hs : 2≤state.2.length ∧ state.2.reverse[1]?.getD 0<B)
    (hm : out∈lownerFloorStep source state) :
    2≤out.2.length ∧ out.2.reverse[1]?.getD 0<B := by
  rcases state with ⟨band,floors⟩
  unfold lownerFloorStep at hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  dsimp only at hs ⊢
  constructor
  · simp only [List.length_cons]; omega
  · have hn : 1<floors.reverse.length := by rw [List.length_reverse]; omega
    rw [List.reverse_cons,List.getElem?_append_left hn]
    exact hs.2

#print axioms au_live_upper_floor
#print axioms au_floor_tail_preserve

private theorem au_live_index_upper_floor (a : LownerArmClass) (hU : 0<a.upper)
    (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []) :
    i.floors[1]?.getD 0 < (⌈a.upper/a.lowerEnd⌉₊ : ℤ) := by
  unfold lownerLiveIndices at hi
  split at hi
  · rename_i h
    simp only [List.mem_flatMap,List.mem_map] at hi
    obtain ⟨⟨floorBand,floors⟩,hf,⟨maskBand,flags⟩,hm,⟨orderBand,order⟩,ho,rfl⟩ := hi
    let start := LownerIndexBand.start a.lowerEnd a.upperEnd
    let s0 : LownerCutSource := ⟨0,0,1⟩
    let s1 : LownerCutSource := ⟨1,0,a.upper⟩
    let initial := [s0,s1].foldl
      (fun states source => states.flatMap (lownerFloorStep source)) [(start,[])]
    have hInitial : ∀ state∈initial,
        2≤state.2.length ∧ state.2.reverse[1]?.getD 0<(⌈a.upper/a.lowerEnd⌉₊:ℤ) := by
      intro state hs
      dsimp only [initial] at hs
      simp only [List.foldl_cons,List.foldl_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hs
      obtain ⟨first,hFirst,hSecond⟩ := List.mem_flatMap.mp hs
      have hw : LownerBandWithin a.lowerEnd a.upperEnd first.1 :=
        floorStepWithin h.1 s0 (start,[]) first (start_within h.2) hFirst
      unfold lownerFloorStep at hFirst hSecond
      obtain ⟨k0,hk0,rfl⟩ := List.mem_map.mp hFirst
      obtain ⟨k1,hk1,rfl⟩ := List.mem_map.mp hSecond
      have hk := au_live_upper_floor a.lowerEnd a.upperEnd a.upper h.1 hU _ hw k1 hk1
      simpa only [List.length_cons,List.length_nil,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.getD_some] using And.intro (show 2≤2 by decide) hk
    have hf' : (floorBand,floors) ∈
        (a.heads.map LownerArmHead.cut).foldl
          (fun states source => states.flatMap (lownerFloorStep source)) initial := hf
    have hb := foldStateInvariant lownerFloorStep
      (fun state : LownerIndexBand × List ℤ => 2≤state.2.length ∧
        state.2.reverse[1]?.getD 0<(⌈a.upper/a.lowerEnd⌉₊:ℤ))
      (au_floor_tail_preserve _) (a.heads.map LownerArmHead.cut) initial hInitial
      (floorBand,floors) hf'
    exact hb.2
  · simp at hi

private theorem au_live_window_upper (a : LownerArmClass) (hU : 0<a.upper)
    (i : LownerFormulaIndex) (hi : i∈lownerLiveIndices a.lowerEnd a.upperEnd a.cuts [])
    (w : LownerFormulaWindow) :
    (armCountedWindowBounds i w).upper≤⌈a.upper/a.lowerEnd⌉₊ := by
  have hk := au_live_index_upper_floor a hU i hi
  unfold armCountedWindowBounds lownerWindowLabelBounds lownerWindowLabelBound
  dsimp only
  split <;> omega

#print axioms au_live_index_upper_floor
#print axioms au_live_window_upper

private theorem au_rawFrame_eval (A : TranslatedArmAffineDesign) (hA : A.SimpleCovers)
    (M : TranslatedArmMode) (u : ℕ) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (hBounds : (armCountedWindowBounds i w).lower≤(armCountedWindowBounds i w).upper)
    (hUpper : (armCountedWindowBounds i w).upper≤
      ⌈(lownerAffineClass A M u).geometry.upper/(lownerAffineClass A M u).geometry.lowerEnd⌉₊)
    (T : ℚ) (hT : A.PreservesSupport T) :
    let a := lownerAffineClass A M u
    let ar := lownerArmClass (A.specialize T) M u
    let c : ℚ := (affineDigitScale a:ℚ)*(affineWeightDenominator a.terms:ℚ)
    let b := armCountedWindowBounds i w
    let V := armCountedWindowDigit i w ar.periods ar.prefixes
    let F : LownerJointFrame ℚ := ⟨(b.labels 1).map (fun j => (1,(V j).value)),
      (b.labels 0).map fun j => ⟨(1,(V j).value),(b.labels 1).map (lownerBlockEntry V j)⟩⟩
    (affineRawWindowFrame a i w).mapValues (fun p => (au_poly p).eval T)=
      F.mapValues (c * ·) := by
  dsimp only
  let a := lownerAffineClass A M u
  let ar := lownerArmClass (A.specialize T) M u
  let c : ℚ := (affineDigitScale a:ℚ)*(affineWeightDenominator a.terms:ℚ)
  let b := armCountedWindowBounds i w
  let V := armCountedWindowDigit i w ar.periods ar.prefixes
  have hd (j : ℕ) (hj : j<b.upper) :
      au_evalDigit T (affineRawWindowDigit a i w j)=armScaleDigit c (V j) := by
    unfold affineRawWindowDigit
    rw [if_pos hj]
    exact au_windowDigit_actual A hA M u i w j T hT
  have hl (j : ℕ) (hj : j<b.upper) :
      pairMap (fun p => (au_poly p).eval T) (affineRawWindowLoad a i w j)=
      (c,c*(V j).value) := by
    unfold affineRawWindowLoad pairMap
    dsimp only
    apply Prod.ext
    · simp [au_poly,Normal.poly_ofList,denote,c,Nat.cast_mul]
    · rw [au_normalAffine_eval]
      simpa only [au_evalDigit,readAffineDigit,armScaleDigit,Bool.false_eq_true,ite_false,ite_true]
        using congrArg LownerDigit.value (hd j hj)
  have he (j k : ℕ) (hj : j<b.upper) (hk : k<b.upper) :
      (au_poly (affineRawWindowEntry a i w j k)).eval T=c*lownerBlockEntry V j k := by
    rw [au_rawEntry_eval a i w j k T (fun hNe linear =>
      au_actual_raw_gap A M u i w j k hNe hj hk hUpper linear)]
    simp only [lownerBlockEntry,hd j hj,hd k hk,armScaleDigit]
    split <;> ring
  unfold affineRawWindowFrame LownerJointFrame.mapValues
  simp only [List.map_map,Function.comp_def,LownerJointRow.mapValues,pairMap]
  apply congrArg₂ LownerJointFrame.mk
  · apply List.map_congr_left
    intro j hj
    have hj' := ((b.mem_labels 1 j hBounds).mp hj).1
    simpa only [pairMap,mul_one] using hl j hj'
  · apply List.map_congr_left
    intro j hj
    have hj' := ((b.mem_labels 0 j hBounds).mp hj).1
    apply congrArg₂ LownerJointRow.mk
    · simpa only [pairMap,mul_one] using hl j hj'
    · apply List.map_congr_left
      intro k hk
      exact he j k hj' (((b.mem_labels 1 k hBounds).mp hk).1)

#print axioms au_rawFrame_eval

private theorem au_common_moment_test (c : ℚ) (hc : c≠0) (z : ℚ) (m : ℚ × ℚ) :
    (c*m.2 == z*(c*m.1))=(m.2 == z*m.1) := by
  have hr : z*(c*m.1)=c*(z*m.1) := by ring
  rw [hr]
  by_cases he : m.2=z*m.1
  · simp only [he,beq_self_eq_true]
  · have hn : c*m.2≠c*(z*m.1) := fun hh => he (mul_left_cancel₀ hc hh)
    simp [he,hn]

private theorem au_common_side_held (c : ℚ) (hc : c≠0) (s : LownerArmSide) (z : ℚ) :
    (LownerArmSide.mk (s.moments.map (fun m => (c*m.1,c*m.2))) s.early).held z=s.held z := by
  have he : (fun m : ℚ × ℚ => (c*m.2 != z*(c*m.1)))=
      (fun m => m.2 != z*m.1) := by
    funext m
    exact congrArg Bool.not (au_common_moment_test c hc z m)
  simp only [LownerArmSide.held,List.length_map,List.any_map,Function.comp_def,he]

private theorem au_common_side_level (c : ℚ) (hc : c≠0) (s : LownerArmSide) :
    (LownerArmSide.mk (s.moments.map (fun m => (c*m.1,c*m.2))) s.early).level=s.level := by
  let f : ℚ × ℚ → ℚ × ℚ := fun m => (c*m.1,c*m.2)
  have hMass : (fun m : ℚ × ℚ => (f m).1 != 0)=(fun m => m.1 != 0) := by
    funext m
    change (c*m.1 != 0)=(m.1 != 0)
    by_cases hm : m.1=0
    · simp only [hm,mul_zero]
    · rw [show (c*m.1 != 0)=true from bne_iff_ne.mpr (mul_ne_zero hc hm),
        show (m.1 != 0)=true from bne_iff_ne.mpr hm]
  have hAll (z : ℚ) : (s.moments.map f).all (fun m => m.2 == z*m.1)=
      s.moments.all (fun m => m.2 == z*m.1) := by
    rw [List.all_map]
    congr 1
    funext m
    exact au_common_moment_test c hc z m
  unfold LownerArmSide.level
  change (((s.moments.map f).find? (fun m => m.1 != 0)).bind _) = _
  rw [List.find?_map]
  change (((s.moments.find? (fun m => (f m).1 != 0)).map f).bind _) = _
  rw [hMass]
  cases hm : s.moments.find? (fun m => m.1 != 0) with
  | none => rfl
  | some m =>
    change (if (s.moments.map f).all (fun p => p.2 == ((f m).2/(f m).1)*p.1)
      then some ((f m).2/(f m).1) else none)=
      (if s.moments.all (fun p => p.2 == (m.2/m.1)*p.1) then some (m.2/m.1) else none)
    have hr : (f m).2/(f m).1=m.2/m.1 := mul_div_mul_left _ _ hc
    rw [hr,hAll]

#print axioms au_common_side_held
#print axioms au_common_side_level

end CatalanCore.Uniform.Content.Generic.UR
