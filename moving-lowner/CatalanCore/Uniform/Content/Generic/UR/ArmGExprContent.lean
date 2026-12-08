module

public import CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaSeamGap
public import CatalanCore.Uniform.Content.Generic.UR.ArmNativeC04

public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedFibreSound
public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprPrimeMatch
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmCountedFormulaRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmCountedFibreSound
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprPrimeMatch

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset HOL MeasureTheory Set Matrix
open scoped Topology

private def armWindowCountsOf (i : LownerFormulaIndex) (periods : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) : List LownerArmWindowCount :=
  i.groups.windows.map fun w => armCountedWindowCount i w periods heads sources

private def armWindowLevelsOf (counts : List LownerArmWindowCount) : List ArmCountedLevel :=
  .first :: (((0 :: counts.flatMap (fun w => w.columns.level.toList ++ w.rows.level.toList)).eraseDups.map
    ArmCountedLevel.finite) ++
    (if counts.any (fun c => c.columns.levelInf || c.rows.levelInf) then [ArmCountedLevel.infinity] else []))

private def armWindowLayerOf (debit : ℚ) (counts : List LownerArmWindowCount) (level : ArmCountedLevel) : Form :=
  lownerArmWeighted debit counts (armCountedLayerWeight level)

/-- Selecting a maximizing counted form provides one of the actual levels
of the retained window counts. -/
private theorem armIndex_counted_layer_of (debit : ℚ) (i : LownerFormulaIndex)
    (periods : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) (x : ℝ) :
    let counts := armWindowCountsOf i periods heads sources
    let forms := armGIndexForms debit i i.groups periods heads sources
    ∃ level ∈ armWindowLevelsOf counts,
      (armGMax forms).cont x = armFormAt (armWindowLayerOf debit counts level) x := by
  dsimp only
  let counts := armWindowCountsOf i periods heads sources
  let forms := armGIndexForms debit i i.groups periods heads sources
  let candidates := (armWindowLevelsOf counts).map (armWindowLayerOf debit counts)
  have hcand : candidates = armWindowLayerOf debit counts .first ::
      (((0 :: counts.flatMap (fun w => w.columns.level.toList ++ w.rows.level.toList)).eraseDups.map
        (fun z => armWindowLayerOf debit counts (.finite z))) ++
      (if counts.any (fun c => c.columns.levelInf || c.rows.levelInf) = true
        then [armWindowLayerOf debit counts .infinity] else [])) := by
    unfold candidates armWindowLevelsOf
    by_cases hc : counts.any (fun c => c.columns.levelInf || c.rows.levelInf) = true
    · simp [hc, List.map_append, Function.comp_def]
    · simp [hc, List.map_append, Function.comp_def]
  have hForms : forms =
      (candidates.foldl (fun fs e => if fs.any (lownerSameForm e) then fs else e :: fs) []).reverse := by
    unfold forms armGIndexForms
    rw [lownerArmCandidateForms, hcand]
    rfl
  have hn : forms ≠ [] := by
    rw [hForms]
    intro h
    have hh := congrArg List.reverse h
    simp only [List.reverse_reverse, List.reverse_nil] at hh
    exact armForm_foldNonempty [] candidates (Or.inr (List.cons_ne_nil _ _)) hh
  obtain ⟨f, hf, _, hVal⟩ := armWinnerLaw_max forms hn x
  have hIn : f.2 ∈ forms :=
    List.mem_of_getElem? ((armOrderedForms_mem forms f.1 f.2).mp (by simpa using hf))
  rw [hForms] at hIn
  have hLayer := (armForm_foldRetains [] candidates f.2 (List.mem_reverse.mp hIn)).resolve_left
    (by simp)
  obtain ⟨level, hLevel, hEq⟩ := List.mem_map.mp hLayer
  exact ⟨level, hLevel, hVal.trans (congrArg (fun f => armFormAt f x) hEq.symm)⟩


private theorem armWindowLayerOf_eval (debit : ℚ) (counts : List LownerArmWindowCount)
    (level : ArmCountedLevel) (x : ℚ) :
    (armWindowLayerOf debit counts level).eval x =
      debit + (counts.map (fun c => (armCountedLayerWeight level c : ℚ) * c.weight.eval x)).sum := by
  unfold armWindowLayerOf lownerArmWeighted
  rw [armCounted_form_eval_fold]
  simp [Form.eval]

private theorem armCountedLayerWeight_fibres_of (i : LownerFormulaIndex)
    (N : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (w : LownerFormulaWindow) (level : ArmCountedLevel)
    (hBounds : (armCountedWindowBounds i w).lower ≤ (armCountedWindowBounds i w).upper) :
    armCountedLayerWeight level (armCountedWindowCount i w N heads sources) =
      armFibreCandidateCount (armCountedWindowFibreOf i w N heads sources 0) level +
      armFibreCandidateCount (armCountedWindowFibreOf i w N heads sources 1) level := by
  classical
  let B := armCountedWindowBounds i w
  let rs := B.labels 0
  let cs := B.labels 1
  let D := armCountedWindowDigit i w N sources
  let E := armCountedWindowEarly i w heads
  let V (j : ℕ) := (D j).value
  let A : Matrix rs.toFinset cs.toFinset ℚ := fun r c => lownerBlockEntry D r.val c.val
  let er := armListIndex rs (armCounted_labels_nodup B 0)
  let ec := armListIndex cs (armCounted_labels_nodup B 1)
  let T := A.submatrix er ec
  let R := V ∘ Subtype.val ∘ er
  let C := V ∘ Subtype.val ∘ ec
  have hF : lownerJointFrameOfMatrix T (fun r => (1, R r)) (fun c => (1, C c)) =
      ⟨cs.map fun j => (1, V j), rs.map fun j => ⟨(1, V j), cs.map (lownerBlockEntry D j)⟩⟩ := by
    unfold lownerJointFrameOfMatrix
    congr 1
    · exact List.ofFn_getElem_eq_map cs (fun j => (1, V j))
    · rw [← List.ofFn_getElem_eq_map rs (fun j => (⟨(1, V j), cs.map (lownerBlockEntry D j)⟩ : LownerJointRow ℚ))]
      congr 1
      funext j
      congr 1
      exact List.ofFn_getElem_eq_map cs (lownerBlockEntry D (rs.get j))
  have hSwap : armCountedWindowFibreOf i w N heads sources 1 = ⟨cs.toFinset, rs.toFinset, A.transpose, V,
      fun j => E j = true, lownerArmPaired sources⟩ := by
    change (⟨cs.toFinset, rs.toFinset, _, V, fun j => E j = true, lownerArmPaired sources⟩ : ArmFibreClass) = _
    congr 1
    ext r c
    exact (lownerBlockEntry_swap D r.val c.val).symm
  rw [hSwap]
  rw [armCountedWindow_count_eq _ _ _ _ _ hBounds]
  change armCountedLayerWeight level ⟨w.weight, ⟨_, lownerArmEarlyCount D E rs cs⟩,
    ⟨_, lownerArmEarlyCount D E cs rs⟩, lownerArmPaired sources⟩ =
    armFibreCandidateCount ⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired sources⟩ level +
    armFibreCandidateCount ⟨cs.toFinset, rs.toFinset, A.transpose, V, fun j => E j = true, lownerArmPaired sources⟩ level
  rw [← hF]
  cases level with
  | first =>
    have h := (lownerJointMoments_kernel T (fun r => (1, R r)) (fun c => (1, C c))).lengths
    simp only [armCountedLayerWeight, armFibreCandidateCount, h.1, h.2]
    exact congrArg₂ (· + ·) (lownerJointKernelReindex A er ec).finrank_eq
      (lownerJointKernelReindex A.transpose ec er).finrank_eq
  | infinity =>
    have h := armJointMoments_heldInf T R C
    dsimp only at h
    have hC : lownerLambdaHeld T (fun _ => 1) 0 =
        lownerLambdaHeld A (fun _ => 1) 0 :=
      armHeld_reindex A er ec (fun _ => 1) 0
    have hR : lownerLambdaHeld T.transpose (fun _ => 1) 0 =
        lownerLambdaHeld A.transpose (fun _ => 1) 0 :=
      armHeld_reindex A.transpose ec er (fun _ => 1) 0
    rw [hC, hR] at h
    have e1 := armFibreRestrictedCount_infinity
      (⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired sources⟩ : ArmFibreClass)
    have e2 := armFibreRestrictedCount_infinity
      (⟨cs.toFinset, rs.toFinset, A.transpose, V, fun j => E j = true, lownerArmPaired sources⟩ : ArmFibreClass)
    simp only [armCountedLayerWeight, LownerArmWindowCount.restrictedInf, LownerArmSide.heldInf,
      armFibreCandidateCount]
    rw [e1, e2, ← h.1, ← h.2]
    change 2 * (if lownerArmPaired sources = true then
        lownerLambdaHeld A (fun _ => 1) 0 + lownerLambdaHeld A.transpose (fun _ => 1) 0
        else max (lownerLambdaHeld A (fun _ => 1) 0) (lownerLambdaHeld A.transpose (fun _ => 1) 0)) =
      (if lownerArmPaired sources = true then
        lownerLambdaHeld A (fun _ => 1) 0 + lownerLambdaHeld A.transpose (fun _ => 1) 0
        else max (lownerLambdaHeld A (fun _ => 1) 0) (lownerLambdaHeld A.transpose (fun _ => 1) 0)) +
      (if lownerArmPaired sources = true then
        lownerLambdaHeld A.transpose (fun _ => 1) 0 + lownerLambdaHeld A (fun _ => 1) 0
        else max (lownerLambdaHeld A.transpose (fun _ => 1) 0) (lownerLambdaHeld A (fun _ => 1) 0))
    generalize lownerLambdaHeld A (fun _ => 1) 0 = x
    generalize lownerLambdaHeld A.transpose (fun _ => 1) 0 = y
    split_ifs <;> omega
  | finite z =>
    have h := lownerJointMoments_held T R C z
    dsimp only at h
    have hC : lownerLambdaHeld T C z = lownerLambdaHeld A (V ∘ Subtype.val) z :=
      armHeld_reindex A er ec (V ∘ Subtype.val) z
    have hR : lownerLambdaHeld T.transpose R z = lownerLambdaHeld A.transpose (V ∘ Subtype.val) z :=
      armHeld_reindex A.transpose ec er (V ∘ Subtype.val) z
    rw [hC, hR] at h
    have hEarlyC := armEarly_card D E rs cs (armCounted_labels_nodup B 1) z (lownerArmPaired sources)
    have hEarlyR := armEarly_card D E cs rs (armCounted_labels_nodup B 0) z (lownerArmPaired sources)
    change (armFibreEarlyCols ⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired sources⟩ z).card = _ at hEarlyC
    have hEntries : (fun (r : cs.toFinset) (c : rs.toFinset) => lownerBlockEntry D r.val c.val) =
        A.transpose := by
      ext r c
      exact (lownerBlockEntry_swap D r.val c.val).symm
    have hRows : (armFibreEarlyRows ⟨rs.toFinset, cs.toFinset, A, V, fun j => E j = true, lownerArmPaired sources⟩ z).card =
        if z = 0 then lownerArmEarlyCount D E cs rs else 0 := by
      rw [armTransposeEarly A V (fun j => E j = true) z (lownerArmPaired sources), ← hEntries]
      exact hEarlyR
    simp only [armCountedLayerWeight, LownerArmWindowCount.restricted, armSide_held,
      armFibreCandidateCount]
    rw [armRestricted_transpose A V (fun j => E j = true) z (lownerArmPaired sources)]
    simp only [armFibreRestrictedCount, h.1, h.2, hEarlyC, hRows, Nat.sub_sub, two_mul]
    have hEarly : (if z = 0 then lownerArmEarlyCount D E rs cs + lownerArmEarlyCount D E cs rs else 0) =
        (if z = 0 then lownerArmEarlyCount D E rs cs else 0) +
          (if z = 0 then lownerArmEarlyCount D E cs rs else 0) := by
      split_ifs <;> simp
    rw [hEarly]

private abbrev armHigherIndexReached (a : LownerArmClass) (i : LownerFormulaIndex) :=
  lownerReachedLabels (armHigherHeads a) i.reached

private abbrev armHigherIndexDepth (a : LownerArmClass) (i : LownerFormulaIndex) :=
  lownerReachedDepth a.terms (armHigherIndexReached a i)

private abbrev armHigherIndexSources (a : LownerArmClass) (i : LownerFormulaIndex) :=
  lownerDepthPrefixes a.prefixes (armHigherIndexReached a i) (armHigherIndexDepth a i)

private abbrev armHigherIndexView (a : LownerArmClass) (i : LownerFormulaIndex) : LownerFormulaIndex :=
  {i with groups := lownerReachedCutView i.groups [0, 1] (armHigherIndexReached a i)}

private def armModeReachedIndices (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List (ℕ × LownerFormulaIndex) :=
  (List.range (armConductor D)).flatMap fun u =>
    let a := lownerArmClass D M u
    (lownerLiveIndices a.lowerEnd a.upperEnd a.cuts (armHigherTests a)).map fun i => (u, i)

private def armModeReachedLayers (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List (ArmFibreClass × ArmCountedLevel) :=
  (armModeReachedIndices D M).flatMap fun (u, i) =>
    let a := lownerArmClass D M u
    let view := armHigherIndexView a i
    let labels := armHigherIndexReached a i
    let sources := armHigherIndexSources a i
    let levels := armWindowLevelsOf (armWindowCountsOf view a.periods labels sources)
    view.groups.windows.flatMap fun w =>
      (List.range 2).flatMap fun b =>
        levels.map fun level => (armCountedWindowFibreOf view w a.periods labels sources b, level)

private def armModeReachedDigits (D : TranslatedArmDesign) (M : TranslatedArmMode) : List LownerDigit :=
  (armModeReachedIndices D M).flatMap fun (u, i) =>
    let a := lownerArmClass D M u
    let view := armHigherIndexView a i
    view.groups.windows.flatMap fun w =>
      (List.range a.periods).map (armCountedWindowDigit view w a.periods (armHigherIndexSources a i))

/-- A computable dimension cap for every counted level in one index. -/
private def armCountedIndexCap (i : LownerFormulaIndex) : ℕ :=
  (i.groups.windows.map fun w =>
    let B := armCountedWindowBounds i w
    (B.labels 0).length + (B.labels 1).length).foldr max 0

private theorem armFibreCandidateCount_le_card (A : ArmFibreClass) (level : ArmCountedLevel) :
    armFibreCandidateCount A level ≤ A.rows.card + A.columns.card := by
  classical
  cases level with
  | first =>
    have h := A.block.mulVecLin.finrank_range_add_finrank_ker
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    change Module.finrank ℚ A.block.mulVecLin.ker ≤ _
    omega
  | infinity =>
    have hC : lownerLambdaHeld A.block (fun _ => (1 : ℚ)) 0 ≤ A.columns.card := by
      rw [Copied.lownerLambda_held_eq_rank]
      simpa only [Fintype.card_coe] using Nat.sub_le
        (Fintype.card A.columns) ((Copied.lownerLambda_appendRow A.block
          (fun i => (fun _ => (1 : ℚ)) i - 0)).rank)
    have hR : lownerLambdaHeld A.block.transpose (fun _ => (1 : ℚ)) 0 ≤ A.rows.card := by
      rw [Copied.lownerLambda_held_eq_rank]
      simpa only [Fintype.card_coe] using Nat.sub_le
        (Fintype.card A.rows) ((Copied.lownerLambda_appendRow A.block.transpose
          (fun i => (fun _ => (1 : ℚ)) i - 0)).rank)
    change armFibreRestrictedCount A.atInfinity 0 ≤ _
    rw [armFibreRestrictedCount_infinity]
    split_ifs <;> omega
  | finite z =>
    have hC : lownerLambdaHeld A.block (A.level ∘ Subtype.val) z ≤ A.columns.card := by
      rw [Copied.lownerLambda_held_eq_rank]
      simpa only [Fintype.card_coe, Function.comp_apply] using Nat.sub_le
        (Fintype.card A.columns) ((Copied.lownerLambda_appendRow A.block
          (fun i => A.level i - z)).rank)
    have hR : lownerLambdaHeld A.block.transpose (A.level ∘ Subtype.val) z ≤ A.rows.card := by
      rw [Copied.lownerLambda_held_eq_rank]
      simpa only [Fintype.card_coe, Function.comp_apply] using Nat.sub_le
        (Fintype.card A.rows) ((Copied.lownerLambda_appendRow A.block.transpose
          (fun i => A.level i - z)).rank)
    change armFibreRestrictedCount A z ≤ _
    unfold armFibreRestrictedCount
    dsimp only
    split_ifs <;> omega

private theorem armCountedWindowFibreOf_le_cap (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (N : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (b : ℕ) (level : ArmCountedLevel) (hw : w ∈ i.groups.windows) :
    armFibreCandidateCount (armCountedWindowFibreOf i w N heads sources b) level ≤
      armCountedIndexCap i := by
  have h := armFibreCandidateCount_le_card (armCountedWindowFibreOf i w N heads sources b) level
  let B := armCountedWindowBounds i w
  have hCard (k : ℕ) : (B.labels k).toFinset.card = (B.labels k).length :=
    List.toFinset_card_of_nodup (armCounted_labels_nodup B k)
  have hParity : (B.labels (b % 2)).length + (B.labels ((b + 1) % 2)).length =
      (B.labels 0).length + (B.labels 1).length := by
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have hs : (b + 1) % 2 = 1 := by omega
      rw [hb, hs]
    · have hs : (b + 1) % 2 = 0 := by omega
      rw [hb, hs, Nat.add_comm]
  change armFibreCandidateCount _ level ≤ _
  apply h.trans
  change (B.labels (b % 2)).toFinset.card + (B.labels ((b + 1) % 2)).toFinset.card ≤ _
  rw [hCard, hCard, hParity]
  exact HOL.le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩)

private def armReachedCountedCap (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  ((armModeReachedIndices D M).map fun (u, i) =>
    armCountedIndexCap (armHigherIndexView (lownerArmClass D M u) i)).foldr max 0

private def armReachedCountedError (D : TranslatedArmDesign) (M : TranslatedArmMode) : ℕ :=
  ((armModeReachedIndices D M).map fun (u, i) =>
    armCountedWindowError D i (armHigherIndexView (lownerArmClass D M u) i)
      (armReachedCountedCap D M)).foldr max 0

private structure ArmModeReachedBounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (H B C : ℕ) : Prop where
  primeTwo : 2 < H
  entryHeight : armModePrimeEnd D M < H
  periods : ∀ u < armConductor D, (lownerArmClass D M u).periods < H
  all : ∀ u < armConductor D, let a := lownerArmClass D M u
    ∀ i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts (armHigherTests a),
      let view := armHigherIndexView a i
      let labels := armHigherIndexReached a i
      let sources := armHigherIndexSources a i
      armCountedWindowError D i view B ≤ C ∧
        ∀ w ∈ view.groups.windows,
          (∀ j < a.periods,
            let digits := armCountedWindowDigit view w a.periods sources j
            digits.value.den < H ∧ digits.derivative.den < H) ∧
          ∀ b : ℕ, ∀ level ∈ armWindowLevelsOf (armWindowCountsOf view a.periods labels sources),
            let A := armCountedWindowFibreOf view w a.periods labels sources b
            armFibreClassHeight A level < H ∧ armFibreCandidateCount A level ≤ B

/-- All heights and discarded-strip debits have uniform bounds over the
declared mode's finitely many classes and retained formula windows. -/
private theorem armModeReachedBounds_exists (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    ∃ H B C : ℕ, ArmModeReachedBounds D M H B C := by
  let indices := armModeReachedIndices D M
  let layers := armModeReachedLayers D M
  let digits := armModeReachedDigits D M
  let period := (List.range (armConductor D)).map (fun u => (lownerArmClass D M u).periods)
  let hts := layers.map (fun (A, level) => armFibreClassHeight A level)
  let dns := digits.map (fun d => max d.value.den d.derivative.den)
  let vals := 2 :: armModePrimeEnd D M :: (period ++ (hts ++ dns))
  let H := vals.foldr max 0 + 1
  let B := (layers.map (fun (A, level) => armFibreCandidateCount A level)).foldr max 0
  let C := (indices.map fun (u, i) =>
    armCountedWindowError D i (armHigherIndexView (lownerArmClass D M u) i) B).foldr max 0
  have hH (v : ℕ) (hv : v ∈ vals) : v < H := Nat.lt_succ_of_le (HOL.le_foldr_max hv)
  refine ⟨H, B, C, hH _ List.mem_cons_self, hH _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, ?_⟩
  · intro u hu
    apply hH
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
    exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, rfl⟩
  · intro u hu
    dsimp only
    intro i hi
    let a := lownerArmClass D M u
    let view := armHigherIndexView a i
    let labels := armHigherIndexReached a i
    let sources := armHigherIndexSources a i
    have hI : (u, i) ∈ indices :=
      List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
    have hC : armCountedWindowError D i view B ≤ C :=
      HOL.le_foldr_max (List.mem_map.mpr ⟨(u, i), hI, rfl⟩)
    refine ⟨hC, ?_⟩
    intro w hw
    constructor
    · intro j hj
      let d := armCountedWindowDigit view w a.periods sources j
      have hd : d ∈ digits := List.mem_flatMap.mpr ⟨(u, i), hI, List.mem_flatMap.mpr
        ⟨w, hw, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩⟩
      have hv : max d.value.den d.derivative.den ∈ vals := by
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
        exact List.mem_append_right _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
      exact ⟨(le_max_left _ _).trans_lt (hH _ hv), (le_max_right _ _).trans_lt (hH _ hv)⟩
    · intro b level hl
      let A := armCountedWindowFibreOf view w a.periods labels sources b
      let A' := armCountedWindowFibreOf view w a.periods labels sources (b % 2)
      have he : A = A' := armCountedWindowFibreOf_parity _ _ _ _ _ (Nat.mod_mod _ _).symm
      have hL : (A', level) ∈ layers :=
        List.mem_flatMap.mpr ⟨(u, i), hI, List.mem_flatMap.mpr ⟨w, hw,
          List.mem_flatMap.mpr ⟨b % 2, List.mem_range.mpr (Nat.mod_lt _ (by decide)),
            List.mem_map.mpr ⟨level, hl, rfl⟩⟩⟩⟩
      have hAt : armFibreClassHeight A' level ∈ vals := by
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(A', level), hL, rfl⟩)
      have hBt : armFibreCandidateCount A' level ≤ B :=
        HOL.le_foldr_max (List.mem_map.mpr ⟨(A', level), hL, rfl⟩)
      change armFibreClassHeight A level < H ∧ armFibreCandidateCount A level ≤ B
      rw [he]
      exact ⟨hH _ hAt, hBt⟩

/-- Retain the existential height only; the score cap and strip error
are explicit formulas independent of ranks and height witnesses. -/
private theorem armModeReachedBounds_explicit (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    ∃ H : ℕ, ArmModeReachedBounds D M H (armReachedCountedCap D M)
      (armReachedCountedError D M) := by
  obtain ⟨H, B, C, hb⟩ := armModeReachedBounds_exists D M
  refine ⟨H, hb.primeTwo, hb.entryHeight, hb.periods, ?_⟩
  intro u hu
  dsimp only
  intro i hi
  have hI : (u, i) ∈ armModeReachedIndices D M :=
    List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_map.mpr ⟨i, hi, rfl⟩⟩
  refine ⟨HOL.le_foldr_max (List.mem_map.mpr ⟨(u, i), hI, rfl⟩), ?_⟩
  intro w hw
  refine ⟨((hb.all u hu i hi).2 w hw).1, ?_⟩
  intro b level hl
  refine ⟨(((hb.all u hu i hi).2 w hw).2 b level hl).1, ?_⟩
  exact (armCountedWindowFibreOf_le_cap _ w _ _ _ b level hw).trans
    (HOL.le_foldr_max (List.mem_map.mpr ⟨(u, i), hI, rfl⟩))

private theorem armWindowLayer_scaled (i : LownerFormulaIndex) (periods n : ℕ)
    (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (debit x : ℚ) (level : ArmCountedLevel)
    (hBounds : ∀ w ∈ i.groups.windows,
      (armCountedWindowBounds i w).lower ≤ (armCountedWindowBounds i w).upper) :
    let counts := armWindowCountsOf i periods heads sources
    (n : ℝ) * armFormAt (armWindowLayerOf debit counts level) (x : ℝ) =
      (∑ k : Fin i.groups.windows.length × Fin 2,
        ((n : ℝ) * (i.groups.windows[k.1.val].weight.eval x : ℝ)) *
          (armFibreCandidateCount (armCountedWindowFibreOf i i.groups.windows[k.1.val]
            periods heads sources (k.2.val + n)) level : ℝ)) + (n : ℝ) * (debit : ℝ) := by
  dsimp only
  rw [show armFormAt (armWindowLayerOf debit (armWindowCountsOf i periods heads sources) level)
      (x : ℝ) = ((armWindowLayerOf debit (armWindowCountsOf i periods heads sources) level).eval x : ℝ)
      by simp [armFormAt, Form.eval]]
  rw [armWindowLayerOf_eval, Rat.cast_add, Rat.cast_list_sum, Fintype.sum_prod_type]
  simp only [armWindowCountsOf, List.map_map]
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn, mul_add, Finset.mul_sum]
  simp only [Function.comp_apply]
  rw [add_comm ((n : ℝ) * (debit : ℝ))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let w := i.groups.windows[j.val]
  have hw : w ∈ i.groups.windows := List.getElem_mem _
  have hB := hBounds w hw
  let A (b : ℕ) := armCountedWindowFibreOf i w periods heads sources b
  let W := armCountedWindowCount i w periods heads sources
  have hWeight : W.weight = w.weight := by
    dsimp only [W]
    rw [armCountedWindow_count_eq _ _ _ _ _ hB]
  have hParity (b k : ℕ) (h : (b + n) % 2 = k % 2) :
      A (b + n) = A k :=
    armCountedWindowFibreOf_parity i w periods heads sources h
  have hSum : (∑ b : Fin 2, armFibreCandidateCount (A (b.val + n)) level) =
      armFibreCandidateCount (A 0) level + armFibreCandidateCount (A 1) level := by
    rw [Fin.sum_univ_two]
    change armFibreCandidateCount (A (0 + n)) level + armFibreCandidateCount (A (1 + n)) level = _
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [hParity 0 0 (by simpa using h), hParity 1 1 (by rw [Nat.add_mod, h])]
    · rw [hParity 0 1 (by simpa using h), hParity 1 0 (by rw [Nat.add_mod, h]), Nat.add_comm]
  change (n : ℝ) * (((armCountedLayerWeight level W : ℚ) * W.weight.eval x : ℚ) : ℝ) =
    ∑ b : Fin 2, ((n : ℝ) * (w.weight.eval x : ℝ)) * (armFibreCandidateCount (A (b.val + n)) level : ℝ)
  simp only [Rat.cast_mul, Rat.cast_natCast]
  rw [hWeight, armCountedLayerWeight_fibres_of i periods heads sources w level hB, ← hSum]
  rw [Nat.cast_sum, ← Finset.mul_sum]
  ring

#print axioms armWindowLayer_scaled
#print axioms armModeReachedBounds_exists

/-- The exact arm expression and its public class density agree away from the
finite affine seams. Both are fixed before the valuation is read. -/
def ArmGExprMatches (D : TranslatedArmDesign) : Prop :=
  ∀ M ∈ D.modes, ∀ u : ZMod (armConductor D), IsUnit u →
    ∀ x : ℝ, 0 < x → x ≤ (armModePrimeEnd D M : ℝ) →
      (∀ q ∈ armModeSeams D M, x ≠ (q : ℝ)) →
      (armGExpr D M u.val).cont x = armModeDensity D M u x

/-- Pointwise native read of the exact arm expression. The bounded debit pays
discarded residue representatives and the paired deletions. -/
def ArmGExprNativeRead (D : TranslatedArmDesign) : Prop :=
  ∀ M ∈ D.modes, ∃ (offset : ℕ) (L C : ℝ), 0 < L ∧ 0 ≤ C ∧
    ∀ (k p : ℕ) [Fact p.Prime],
      let n := armScale D k
      0 < n →
      L * (n : ℝ) < (p : ℝ) ^ 2 →
      (p : ℝ) ≤ (n : ℝ) * (armModePrimeEnd D M : ℝ) →
      p ∉ armConductorPrimes D → p ∉ armFormulaBad D M offset n →
      ∀ deleted : List ℕ, deleted.length ≤ D.depth → (∀ t ∈ deleted, t < n) →
      (⌊(armGExpr D M (p : ZMod (armConductor D)).val).disc n p - C⌋ : WithTop ℤ) ≤
        armNativeValuation D M n deleted p

/-- The same bounded debit gives the L0 bulk witness once the two exact
formulas have been identified. -/
theorem armBulkBound_of_gexpr (D : TranslatedArmDesign) (hMatch : ArmGExprMatches D)
    (hRead : ArmGExprNativeRead D) : ArmBulkBound D := by
  intro M hM
  obtain ⟨offset, L, C, hL, hC, hr⟩ := hRead M hM
  let H : ℝ := armModePrimeEnd D M
  refine ⟨offset, L, (C + 1) * H ^ 2, hL, by positivity, ?_⟩
  intro k p hp
  dsimp only
  intro hn hlarge hwindow hconductor hbad deleted hdel hnode
  let n := armScale D k
  let u : ZMod (armConductor D) := p
  let x : ℝ := (p : ℝ) / n
  let E := armGExpr D M u.val
  let a := (n : ℝ) * armModeDensity D M u x
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hl : 0 < x := div_pos hpR hnR
  have hu : x ≤ H := (div_le_iff₀ hnR).mpr (by simpa only [H, mul_comm] using hwindow)
  have hQ : ¬ p ∣ armConductor D := fun h =>
    hconductor (hp.out.mem_primeFactors h (armConductor_pos D).ne')
  have huUnit : IsUnit u := by
    letI : NeZero (armConductor D) := ⟨(armConductor_pos D).ne'⟩
    change IsUnit (p : ZMod (armConductor D))
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hQ
  have hOff (q : ℚ) (hq : q ∈ armModeSeams D M) : x ≠ (q : ℝ) := by
    intro he
    have hpq : (p : ℝ) = (q : ℝ) * (n : ℝ) := (div_eq_iff hnR.ne').mp he
    have hs := armFormula_seam_gap D M hn hp.out hbad hq
    rw [hpq, sub_self, abs_zero] at hs
    exact (not_lt_of_ge (by positivity : (0 : ℝ) ≤ (offset : ℝ) / q.den)) hs
  have hE : E.disc n p = a := by
    change (armGExpr D M u.val).disc n p = a
    rw [armGExpr_disc_eq _ _ _ _ _ hn, hMatch M hM u huUnit x hl hu hOff]
  let w : ℤ := ⌊a - C⌋
  have hv := hr k p hn hlarge hwindow hconductor hbad deleted hdel hnode
  change (⌊E.disc n p - C⌋ : WithTop ℤ) ≤ armNativeValuation D M n deleted p at hv
  rw [hE] at hv
  refine ⟨w, hv, ?_⟩
  change |(w : ℝ) - a| ≤ (C + 1) * H ^ 2 * ((n : ℝ) / p) ^ 2
  have hErr : |(w : ℝ) - a| ≤ C + 1 := by
    have h₁ : (w : ℝ) ≤ a - C := Int.floor_le _
    have h₂ : a - C < (w : ℝ) + 1 := Int.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hScale : 1 ≤ H * ((n : ℝ) / p) := by
    rw [← mul_div_assoc, le_div_iff₀ hpR, one_mul]
    simpa only [H, mul_comm] using hwindow
  have hPow : 1 ≤ (H * ((n : ℝ) / p)) ^ 2 := by
    nlinarith only [hScale, sq_nonneg (H * ((n : ℝ) / p) - 1)]
  calc
    _ ≤ C + 1 := hErr
    _ ≤ (C + 1) * (H * ((n : ℝ) / p)) ^ 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ C + 1)
    _ = _ := by ring

#print axioms armBulkBound_of_gexpr

/-- The class average of the continuum expression is the signed mode value
when it agrees on the positive physical axis almost everywhere. -/
theorem armGExpr_modeIntegral_of_ae (D : TranslatedArmDesign) [NeZero (armConductor D)]
    (hD : D.Covers) (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hMatch : ∀ u : ZMod (armConductor D), IsUnit u →
      ∀ᵐ x : ℝ, 0 < x → x ≤ (armModePrimeEnd D M : ℝ) →
        (armGExpr D M u.val).cont x = armModeDensity D M u x) :
    ((armConductor D).totient : ℝ)⁻¹ *
      (∑ u ∈ unitClasses (armConductor D),
        ∫ x in Ioo 0 (armModePrimeEnd D M : ℝ), (armGExpr D M u.val).cont x) =
      (guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) := by
  rw [← arm_mode_integral D M (armModePrimeEnd D M : ℚ) (arm_formula_support D hD M hM)]
  simp only [Rat.cast_natCast]
  apply congrArg (((armConductor D).totient : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro u hu
  have hUnit := (mem_unitClasses _ _).mp hu
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [hMatch u hUnit] with x hx hDom
  exact hx hDom.1 hDom.2.le

/-- Agreement off the finite mode seams suffices for the same signed integral. -/
theorem armGExpr_modeIntegral (D : TranslatedArmDesign) [NeZero (armConductor D)]
    (hD : D.Covers) (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hMatch : ArmGExprMatches D) :
    ((armConductor D).totient : ℝ)⁻¹ *
      (∑ u ∈ unitClasses (armConductor D),
        ∫ x in Ioo 0 (armModePrimeEnd D M : ℝ), (armGExpr D M u.val).cont x) =
      (guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) := by
  apply armGExpr_modeIntegral_of_ae D hD M hM
  intro u hUnit
  have hSeams : ∀ᵐ x : ℝ, ∀ q ∈ armModeSeams D M, x ≠ (q : ℝ) := by
    rw [eventually_all_finset]
    intro q _
    exact volume.ae_ne (q : ℝ)
  filter_upwards [hSeams] with x hx hl hu
  exact hMatch M hM u hUnit x hl hu hx

/-- Exact signed mode value for the order-one class expression. -/
theorem armGExpr_simple_modeIntegral (D : TranslatedArmDesign) [NeZero (armConductor D)]
    (hD : D.Covers) (M : TranslatedArmMode) (hM : M ∈ D.modes)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) :
    ((armConductor D).totient : ℝ)⁻¹ *
      (∑ u ∈ unitClasses (armConductor D),
        ∫ x in Ioo 0 (armModePrimeEnd D M : ℝ), (armGExpr D M u.val).cont x) =
      (guardedAffineValue .direct (translatedArmModeTerms D M) : ℝ) := by
  apply armGExpr_modeIntegral_of_ae D hD M hM
  intro u _
  filter_upwards [armGExpr_simple_ae D M u.val hSimple] with x hx hPos _
  exact hx hPos

/-- The original class-indexed L0 content theorem consumes the exact
expression's native read and its classwise formula identity. -/
theorem arm_content_of_gexpr (D : TranslatedArmDesign) (hD : D.Covers)
    (hMatch : ArmGExprMatches D) (hRead : ArmGExprNativeRead D)
    {e : ClosedExpr} (he : armLambdaFormula D = some e)
    (mode : ℕ → TranslatedArmMode) (hMode : ∀ k, mode k ∈ D.modes)
    (deleted : ℕ → List ℕ)
    (hDel : ∀ k, (deleted (armScale D k)).length ≤ D.depth)
    (hNode : ∀ k t, t ∈ deleted (armScale D k) → t < armScale D k) :
    (e.eval : EReal) ≤ liminf (fun k : ℕ =>
      let n := armScale D k
      let M := mode k
      masterIntContent (armNativeValuation D M n (deleted n))
        (primeWindow (armModePrimeEnd D M : ℝ)⁻¹ n) 0 n) atTop :=
  arm_content D hD (armBulkBound_of_gexpr D hMatch hRead) he mode hMode deleted hDel hNode

#print axioms armGExpr_modeIntegral
#print axioms armGExpr_simple_modeIntegral
#print axioms arm_content_of_gexpr

end CatalanCore.Uniform.Content.Generic.UR



