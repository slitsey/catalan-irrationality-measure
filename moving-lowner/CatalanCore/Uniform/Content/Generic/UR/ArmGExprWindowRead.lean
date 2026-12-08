module

public import CatalanCore.Uniform.Content.Generic.UR.ArmGExprPrimeMatch
public import CatalanCore.Uniform.Content.Generic.UR.ArmLiveIndexUnique
public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedFormulaRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmGExprPrimeMatch
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.ArmLiveIndexUnique
import all CatalanCore.Uniform.Content.Generic.UR.ArmLiveIndexRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmHigher

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL
open scoped Classical

private def armLiveIndexMaximum (a : LownerArmClass) (i : LownerFormulaIndex) : GExpr :=
  armGMax (armGIndexForms (-2 * (1 + a.sigma)) i i.groups a.periods
    (a.heads.map LownerArmHead.label) a.prefixes)

private theorem armIndex_positive_domain (a : LownerArmClass) (i : LownerFormulaIndex)
    (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []) (x : ℚ)
    (hx : i.band.Contains x) : a.lowerEnd < x ∧ x < a.upperEnd := by
  have h := lownerLiveIndices_band_bounds _ _ _ _ _ hi
  exact ⟨h.2.1.trans_lt hx.1, hx.2.trans_le h.2.2.2⟩

private theorem armGExpr_window_eval (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) (x : ℚ) (hx : 0 < x) :
    let a := lownerArmClass D M u
    x ∉ armSimpleFormulaTieSites a →
    (armGExpr D M u).cont (x : ℝ) = (armGLow a.lowerEnd (-2 * (1 + a.sigma))).cont (x : ℝ) +
      (((lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []).filter (fun i => decide (i.band.Contains x))).map
        (fun i => (armLiveIndexMaximum a i).cont (x : ℝ))).sum := by
  dsimp only
  intro hSites
  let a := lownerArmClass D M u
  let inds := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []
  let debit : ℚ := -2 * (1 + a.sigma)
  let heads := a.heads.map LownerArmHead.label
  have hS (i : LownerFormulaIndex) (hi : i ∈ inds) :
      (armGIndexGuard a i).cont [] (x : ℝ) ↔ i.band.Contains x := by
    have h := armGIndexGuard_at a i hi (x : ℝ) (Rat.cast_pos.mpr hx) (by
      intro g hg he
      apply hSites
      rw [Rat.cast_injective he]
      apply List.mem_toFinset.mpr
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨i, hi, List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩⟩)))
    exact h.trans (by simp only [armBandAt, LownerIndexBand.Contains, Rat.cast_lt])
  have hSum (xs : List LownerFormulaIndex) (hSub : ∀ i ∈ xs, i ∈ inds) :
      (armGSum (xs.map fun i => armGIndex a debit i i.groups heads a.prefixes)).cont (x : ℝ) =
        ((xs.filter (fun i => decide (i.band.Contains x))).map
          (fun i => (armLiveIndexMaximum a i).cont (x : ℝ))).sum := by
    induction xs with
    | nil => exact armGZero_cont _
    | cons i xs ih =>
      have hi := hS i (hSub i List.mem_cons_self)
      change (if (armGIndexGuard a i).cont [] (x : ℝ) then (armLiveIndexMaximum a i).cont (x : ℝ)
        else armGZero.cont (x : ℝ)) +
        (armGSum (xs.map fun j => armGIndex a debit j j.groups heads a.prefixes)).cont (x : ℝ) = _
      rw [ih (fun j hj => hSub j (List.mem_cons_of_mem _ hj))]
      by_cases h : i.band.Contains x
      · simp [hi.mpr h, h]
      · have hg : ¬ (armGIndexGuard a i).cont [] (x : ℝ) := fun hh => h (hi.mp hh)
        simp [hg, h, armGZero_cont]
  simp only [armGExpr, hSimple, ite_true, armGSimple]
  change (armGLow a.lowerEnd debit).cont (x : ℝ) +
      (armGSum (inds.map fun i => armGIndex a debit i i.groups heads a.prefixes)).cont (x : ℝ) = _
  rw [hSum inds (fun _ h => h)]

private theorem armGExpr_low_act (a : LownerArmClass) (x : ℚ) (hx : 0 < x) (hLo : x < a.lowerEnd) :
    (armGLow a.lowerEnd (-2 * (1 + a.sigma))).cont (x : ℝ) = -2 * (1 + (a.sigma : ℝ)) := by
  change (if (armGWindow 0 a.lowerEnd).cont [] (x : ℝ) then
      (armGLine ⟨-2 * (1 + a.sigma), 0⟩).cont (x : ℝ) else armGZero.cont (x : ℝ)) = _
  have h := (armGWindow_at 0 a.lowerEnd (x : ℝ)).mpr
    (by exact_mod_cast (show (0 : ℚ) < x ∧ x < a.lowerEnd from ⟨hx, hLo⟩))
  rw [if_pos h, armGLine_cont]
  simp [armFormAt]

private theorem armGExpr_low_inact (a : LownerArmClass) (x : ℚ) (hLo : a.lowerEnd ≤ x) :
    (armGLow a.lowerEnd (-2 * (1 + a.sigma))).cont (x : ℝ) = 0 := by
  change (if (armGWindow 0 a.lowerEnd).cont [] (x : ℝ) then
      (armGLine ⟨-2 * (1 + a.sigma), 0⟩).cont (x : ℝ) else armGZero.cont (x : ℝ)) = _
  rw [if_neg, armGZero_cont]
  exact fun hh => (not_lt_of_ge (Rat.cast_le.mpr hLo)) ((armGWindow_at _ _ _).mp hh).2

/-- Below the low cut only the exact constant debit remains. -/
theorem armGExpr_simple_low_value (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) (x : ℚ) (hx : 0 < x) :
    let a := lownerArmClass D M u
    x ∉ armSimpleFormulaTieSites a → x < a.lowerEnd →
    (armGExpr D M u).cont (x : ℝ) = -2 * (1 + (a.sigma : ℝ)) := by
  dsimp only
  intro hSites hLo
  rw [armGExpr_window_eval D M u hSimple x hx hSites, armGExpr_low_act _ _ hx hLo]
  have hEmpty : (lownerLiveIndices (lownerArmClass D M u).lowerEnd (lownerArmClass D M u).upperEnd
      (lownerArmClass D M u).cuts []).filter (fun i => decide (i.band.Contains x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi hh
    exact hLo.not_ge (armIndex_positive_domain _ i hi x (of_decide_eq_true hh)).1.le
  simp [hEmpty]

/-- Above both class cuts the exact class expression vanishes. -/
theorem armGExpr_simple_upper_value (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) (x : ℚ) (hx : 0 < x) :
    let a := lownerArmClass D M u
    x ∉ armSimpleFormulaTieSites a → max a.lowerEnd a.upperEnd < x →
    (armGExpr D M u).cont (x : ℝ) = 0 := by
  dsimp only
  intro hSites hHi
  rw [armGExpr_window_eval D M u hSimple x hx hSites,
    armGExpr_low_inact _ _ ((le_max_left _ _).trans hHi.le)]
  have hEmpty : (lownerLiveIndices (lownerArmClass D M u).lowerEnd (lownerArmClass D M u).upperEnd
      (lownerArmClass D M u).cuts []).filter (fun i => decide (i.band.Contains x)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi hh
    have hz := (armIndex_positive_domain _ i hi x (of_decide_eq_true hh)).2
    exact hHi.not_ge (hz.le.trans (le_max_right _ _))
  simp [hEmpty]

/-- The unique live interior index supplies exactly one counted level for
the class expression. -/
theorem armGExpr_simple_body_value (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true)
    (x : ℚ) (hx : 0 < x) (i : LownerFormulaIndex) :
    let a := lownerArmClass D M u
    x ∉ armSimpleFormulaTieSites a → ArmClassCutRead a x i →
    ∃ level ∈ armIndexCandidateLevels a i,
      (armGExpr D M u).cont (x : ℝ) = ((armCountedLayerForm a i level).eval x : ℝ) := by
  dsimp only
  intro hSites hRead
  let a := lownerArmClass D M u
  have hLo := (armIndex_positive_domain a i hRead.live x hRead.atPoint).1
  have hOne := armLiveSimpleIndex_active a.lowerEnd a.upperEnd x a.cuts hx i hRead.live hRead.atPoint
  rw [armGExpr_window_eval D M u hSimple x hx hSites, armGExpr_low_inact _ _ hLo.le, hOne]
  obtain ⟨level, hl, hv⟩ := armGIndex_counted_layer a i (x : ℝ)
  refine ⟨level, hl, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  simpa only [Rat.cast_add, Rat.cast_mul, Form.eval, armLiveIndexMaximum] using hv

private def armSignedTest (g : RootAtom) (b : Bool) : RootAtom :=
  if b then g else lownerOppositeGuard g

private theorem armOpposite_holds (g : RootAtom) (x : ℝ) :
    (lownerOppositeGuard g).holds x ↔ ¬ g.holds x := by
  cases h : g.strict <;>
    simp only [lownerOppositeGuard, RootAtom.holds, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, Rat.cast_neg, neg_mul, not_le, not_lt] <;>
    constructor <;> intro hh <;> linarith

private theorem armMaskStep_active (g : RootAtom) (a out : LownerIndexBand × List Bool)
    (ha : a.1.Valid) (hm : out ∈ lownerMaskStep g a) (x : ℚ) :
    out.1.Valid ∧ (out.1.Contains x → a.1.Contains x) := by
  simp only [lownerMaskStep, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · exact ⟨(armRestrictOption_at a.1 b ha g x hb).1,
      fun hx => ((armRestrictOption_at a.1 b ha g x hb).2 hx).1⟩
  · exact ⟨(armRestrictOption_at a.1 b ha (lownerOppositeGuard g) x hb).1,
      fun hx => ((armRestrictOption_at a.1 b ha (lownerOppositeGuard g) x hb).2 hx).1⟩

private theorem armMaskStep_one (g : RootAtom) (a : LownerIndexBand × List Bool)
    (ha : a.1.Valid) (x : ℚ) :
    ((lownerMaskStep g a).filter (fun s => decide (s.1.Contains x))).length ≤ 1 := by
  let branch (g' : RootAtom) (b : Bool) :=
    ((a.1.restrict? g').toList.map fun out => (out, b :: a.2)).filter
      (fun s => decide (s.1.Contains x))
  have hLen (g' : RootAtom) (b : Bool) : (branch g' b).length ≤ 1 := by
    unfold branch
    refine (List.length_filter_le _ _).trans ?_
    cases a.1.restrict? g' <;> simp
  have hNone (g' : RootAtom) (b : Bool) (hNo : ¬ g'.holds (x : ℝ)) :
      branch g' b = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro s hs hp
    obtain ⟨out, hOut, rfl⟩ := List.mem_map.mp hs
    exact hNo (armScaledInterior_holds g' x
      ((armRestrictOption_at a.1 out ha g' x hOut).2 (of_decide_eq_true hp)).2)
  simp only [lownerMaskStep, List.filter_append, List.length_append]
  change (branch g true).length + (branch (lownerOppositeGuard g) false).length ≤ 1
  by_cases h : g.holds (x : ℝ)
  · rw [hNone _ _ (fun hOpp => (armOpposite_holds g x).mp hOpp h), List.length_nil, add_zero]
    exact hLen g true
  · rw [hNone _ _ h, List.length_nil, zero_add]
    exact hLen (lownerOppositeGuard g) false

private theorem armMask_run_at (tests : List RootAtom)
    (states : List (LownerIndexBand × List Bool)) (a : LownerIndexBand) (flags : List Bool)
    (x : ℚ) (ha : (a, flags) ∈ states) (haV : a.Valid) (haX : a.Contains x)
    (hOff : ∀ g ∈ tests, ∀ b : Bool, (x : ℝ) ≠ (armMatchSite (armSignedTest g b) : ℝ)) :
    ∃ out, (out, (tests.map fun g => decide (g.holds (x : ℝ))).reverse ++ flags) ∈
      tests.foldl (fun ys g => ys.flatMap (lownerMaskStep g)) states ∧
      out.Valid ∧ out.Contains x := by
  induction tests generalizing states a flags with
  | nil => exact ⟨a, ha, haV, haX⟩
  | cons g tests ih =>
    let b := decide (g.holds (x : ℝ))
    let atom := armSignedTest g b
    have hHolds : atom.holds (x : ℝ) := by
      by_cases hg : g.holds (x : ℝ)
      · simpa only [atom, armSignedTest, b, decide_eq_true hg, ite_true] using hg
      · have h := (armOpposite_holds g x).mpr hg
        simpa only [atom, armSignedTest, b, decide_eq_false hg, Bool.false_eq_true, ite_false] using h
    have hInterior := (armScaled_at_site atom x (hOff g List.mem_cons_self b)).mpr hHolds
    have hat : (a.restrict atom).Contains x :=
      (armBand_clip_at a haV x [atom]).mpr ⟨haX, by simpa only [List.mem_singleton, forall_eq]⟩
    have hV := a.valid_restrict haV atom
    have hSome : a.restrict? atom = some (a.restrict atom) := by
      simp [LownerIndexBand.restrict?, armBand_live _ hV hat]
    have hMem : (a.restrict atom, b :: flags) ∈ states.flatMap (lownerMaskStep g) := by
      apply List.mem_flatMap.mpr
      refine ⟨(a, flags), ha, ?_⟩
      cases hb : b
      · have hEq : atom = lownerOppositeGuard g := by simp [atom, armSignedTest, hb]
        simp [lownerMaskStep, hEq, hEq ▸ hSome]
      · have hEq : atom = g := by simp [atom, armSignedTest, hb]
        simp [lownerMaskStep, hEq, hEq ▸ hSome]
    obtain ⟨out, hOut, hOutV, hOutX⟩ := ih _ _ _ hMem hV hat
      (fun q hq e => hOff q (List.mem_cons_of_mem _ hq) e)
    exact ⟨out, by simpa only [List.foldl_cons, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, b] using hOut, hOutV, hOutX⟩

private theorem armInsertOrder_perm (g : LownerCutGroup) (pre xs : List LownerCutGroup)
    (b : LownerIndexBand) (out : LownerIndexBand × List LownerCutGroup)
    (h : out ∈ lownerInsertOrder g pre b xs) :
    out.2.Perm (pre.reverse ++ g :: xs) := by
  induction xs generalizing pre b with
  | nil =>
    simp only [lownerInsertOrder, List.mem_singleton] at h
    subst out
    simp only [List.reverseAux_eq, List.Perm.refl]
  | cons s xs ih =>
    simp only [lownerInsertOrder, List.mem_append, List.mem_map, List.mem_flatMap] at h
    rcases h with ⟨a, _, rfl⟩ | ⟨a, _, h⟩
    · rw [List.reverseAux_eq]
    · exact (ih (s :: pre) a h).trans (by
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
          (List.Perm.swap g s xs).append_left pre.reverse)

private theorem armOrder_perm_run (todo : List LownerCutGroup)
    (states : List (LownerIndexBand × List LownerCutGroup)) (out : LownerIndexBand × List LownerCutGroup)
    (hm : out ∈ todo.foldl (fun ys g => ys.flatMap (lownerOrderStep g)) states) :
    ∃ a ∈ states, out.2.Perm (todo.reverse ++ a.2) := by
  induction todo generalizing states with
  | nil => exact ⟨out, hm, by simp⟩
  | cons g todo ih =>
    obtain ⟨a, ha, hp⟩ := ih _ hm
    obtain ⟨b, hb, hStep⟩ := List.mem_flatMap.mp ha
    have hba := armInsertOrder_perm g [] b.2 b.1 a hStep
    refine ⟨b, hb, hp.trans ?_⟩
    simpa only [List.reverse_nil, List.nil_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] using hba.append_left todo.reverse

/-- Refining the live physical index by the exact reach tests leaves its
floors and its ordered cut groups unchanged. -/
private theorem armLiveIndex_refine (a : LownerArmClass) (x : ℚ) (fine : LownerFormulaIndex)
    (hr : ArmClassCutRead a x fine) (tests : List RootAtom)
    (hOff : ∀ g ∈ tests, ∀ b : Bool, (x : ℝ) ≠ (armMatchSite (armSignedTest g b) : ℝ)) :
    ∃ i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts tests,
      i.band.Contains x ∧ i.floors = fine.floors ∧ i.groups = fine.groups ∧
      i.reached = tests.map (fun g => decide (g.holds (x : ℝ))) := by
  have h := hr.live
  unfold lownerLiveIndices at h
  split at h
  · rename_i hDomain
    simp only [List.mem_flatMap, List.mem_map, List.foldl_nil, List.mem_singleton] at h
    obtain ⟨⟨floorBand, floorsRev⟩, hFloor, _, rfl, ⟨fineBand, order⟩, hOrd, hFine⟩ := h
    let groups := lownerGroupCuts ((a.cuts.zip floorsRev.reverse).map fun (g, k) => (g.label, g.cut k))
    change (fineBand, order) ∈ groups.interior.foldl
      (fun ys g => ys.flatMap (lownerOrderStep g)) [(floorBand, [])] at hOrd
    have hFineBand : fine.band = fineBand := congrArg LownerFormulaIndex.band hFine.symm
    have hFineGroups : fine.groups = {groups with interior := order} :=
      congrArg LownerFormulaIndex.groups hFine.symm
    have hFineFloors : fine.floors = floorsRev.reverse := congrArg LownerFormulaIndex.floors hFine.symm
    have hFineAt : fineBand.Contains x := hFineBand ▸ hr.atPoint
    have hFloorV : floorBand.Valid := by
      let start := LownerIndexBand.start a.lowerEnd a.upperEnd
      have hs : start.Valid := ⟨(guardedClip_bounds _ _ []).1, (guardedClip_bounds _ _ []).2.1⟩
      exact foldStateInvariant lownerFloorStep (fun s => s.1.Valid)
        (fun s a b ha hb => (armFloor_active_step x s a b ha hb).1)
        a.cuts [(start, [])] (by simp [hs]) (floorBand, floorsRev) hFloor
    let op (s : LownerIndexBand × List LownerCutGroup) := decide (s.1.Contains x)
    have hStep (g : LownerCutGroup) (a : LownerIndexBand × List LownerCutGroup)
        (ha : a.1.Valid) (b : LownerIndexBand × List LownerCutGroup) (hb : b ∈ lownerOrderStep g a) :
        b.1.Valid ∧ (op b = true → op a = true) := by
      have hh := armInsert_active_step x g [] a.2 a.1 ha b hb
      exact ⟨hh.1, fun hp => decide_eq_true (hh.2 (of_decide_eq_true hp))⟩
    obtain ⟨s, hs, hActive⟩ := armFold_active_back _ lownerOrderStep
      (fun s => s.1.Valid) op hStep _ (by simp [hFloorV]) (fineBand, order) hOrd (decide_eq_true hFineAt)
    obtain rfl := List.mem_singleton.mp hs
    have hFloorAt : floorBand.Contains x := of_decide_eq_true hActive
    obtain ⟨s, hs, hPerm⟩ := armOrder_perm_run _ _ _ hOrd
    obtain rfl := List.mem_singleton.mp hs
    have hPerm : order.Perm groups.interior :=
      (by simpa only [List.append_nil] using hPerm : order.Perm groups.interior.reverse).trans
        (List.reverse_perm _)
    have hSorted : order.Pairwise (fun f g => f.form.eval x < g.form.eval x) := by
      have h := hr.ordered
      rw [hFineGroups, List.pairwise_cons, List.pairwise_append] at h
      exact h.2.1
    have hDistinct : groups.interior.Pairwise (fun f g => f.form.eval x ≠ g.form.eval x) :=
      (hSorted.imp (fun h => h.ne)).perm hPerm (fun h => h.symm)
    obtain ⟨maskBand, hMask, hMaskV, hMaskAt⟩ := armMask_run_at tests [(floorBand, [])]
      floorBand [] x List.mem_cons_self hFloorV hFloorAt hOff
    obtain ⟨out, rest, hRest, _, hAt, hRestPerm, hRestSorted⟩ :=
      armOrder_run_at groups.interior [] [(maskBand, [])] maskBand x List.mem_cons_self
        hMaskV hMaskAt (by simp) hDistinct (by simp)
    have hSame : rest = order := by
      apply List.Perm.eq_of_pairwise (le := fun f g : LownerCutGroup => f.form.eval x < g.form.eval x)
        (fun _ _ _ _ hfg hgf => (lt_asymm hfg hgf).elim) hRestSorted hSorted
      exact (by simpa only [List.append_nil] using hRestPerm : rest.Perm groups.interior.reverse).trans
        ((List.reverse_perm _).trans hPerm.symm)
    let flags := tests.map fun g => decide (g.holds (x : ℝ))
    let i : LownerFormulaIndex := ⟨out, floorsRev.reverse, flags, {groups with interior := rest}⟩
    refine ⟨i, ?_, hAt, hFineFloors.symm, ?_, rfl⟩
    · rw [lownerLiveIndices, ite_eq_left hDomain]
      apply List.mem_flatMap.mpr
      refine ⟨(floorBand, floorsRev), hFloor, List.mem_flatMap.mpr ?_⟩
      refine ⟨(maskBand, flags.reverse), by simpa only [flags, List.append_nil] using hMask, ?_⟩
      exact List.mem_map.mpr ⟨(out, rest), hRest, by simp [i, groups]⟩
    · rw [hFineGroups, ← hSame]
  · simp at h

/-- The compiler has at most one index containing a given positive
coordinate, including multiplicity and all binary reach refinements. -/
private theorem armLiveIndex_active_one (lo hi x : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (hx : 0 < x) :
    ((lownerLiveIndices lo hi sources tests).filter (fun q => decide (q.band.Contains x))).length ≤ 1 := by
  rw [lownerLiveIndices]
  split
  · let start := LownerIndexBand.start lo hi
    let floors := sources.foldl (fun ys s => ys.flatMap (lownerFloorStep s)) [(start, [])]
    let active (q : LownerFormulaIndex) := decide (q.band.Contains x)
    let fp (s : LownerIndexBand × List ℤ) := decide (s.1.Contains x)
    let mp (s : LownerIndexBand × List Bool) := decide (s.1.Contains x)
    let op (s : LownerIndexBand × List LownerCutGroup) := decide (s.1.Contains x)
    let masks (s : LownerIndexBand × List ℤ) :=
      tests.foldl (fun ys g => ys.flatMap (lownerMaskStep g)) [(s.1, [])]
    let nextMask (s : LownerIndexBand × List ℤ) (m : LownerIndexBand × List Bool) :
        List LownerFormulaIndex :=
      let fs := s.2.reverse
      let groups := lownerGroupCuts ((sources.zip fs).map fun (g, k) => (g.label, g.cut k))
      (groups.interior.foldl (fun ys g => ys.flatMap (lownerOrderStep g)) [(m.1, [])]).map
        (fun (band, order) => ⟨band, fs, m.2.reverse, {groups with interior := order}⟩)
    let nextFloor (s : LownerIndexBand × List ℤ) := (masks s).flatMap (nextMask s)
    change ((floors.flatMap nextFloor).filter active).length ≤ 1
    have hStart : start.Valid := ⟨(guardedClip_bounds lo hi []).1, (guardedClip_bounds lo hi []).2.1⟩
    have hFV : ∀ a ∈ floors, a.1.Valid := foldStateInvariant lownerFloorStep
      (fun s => s.1.Valid) (fun s a b ha hb => (armFloor_active_step x s a b ha hb).1)
      _ _ (by simp [hStart])
    have hFStep (s : LownerCutSource) (a : LownerIndexBand × List ℤ) (ha : a.1.Valid)
        (b : LownerIndexBand × List ℤ) (hb : b ∈ lownerFloorStep s a) :
        b.1.Valid ∧ (fp b = true → fp a = true) := by
      have h := armFloor_active_step x s a b ha hb
      exact ⟨h.1, fun ht => decide_eq_true (h.2 (of_decide_eq_true ht))⟩
    have hFOne := armFold_active_one sources lownerFloorStep (fun s => s.1.Valid) fp hFStep
      (fun s a ha => armFloor_active_one x hx s a ha)
      [(start, [])] (by simp [hStart]) (by simp [List.filter_cons] <;> split <;> simp)
    have hMStep (g : RootAtom) (a : LownerIndexBand × List Bool) (ha : a.1.Valid)
        (b : LownerIndexBand × List Bool) (hb : b ∈ lownerMaskStep g a) :
        b.1.Valid ∧ (mp b = true → mp a = true) := by
      have h := armMaskStep_active g a b ha hb x
      exact ⟨h.1, fun ht => decide_eq_true (h.2 (of_decide_eq_true ht))⟩
    have hOStep (g : LownerCutGroup) (a : LownerIndexBand × List LownerCutGroup)
        (ha : a.1.Valid) (b : LownerIndexBand × List LownerCutGroup) (hb : b ∈ lownerOrderStep g a) :
        b.1.Valid ∧ (op b = true → op a = true) := by
      have h := armInsert_active_step x g [] a.2 a.1 ha b hb
      exact ⟨h.1, fun ht => decide_eq_true (h.2 (of_decide_eq_true ht))⟩
    have hMaskV (s : LownerIndexBand × List ℤ) (hs : s ∈ floors) : ∀ m ∈ masks s, m.1.Valid :=
      foldStateInvariant lownerMaskStep (fun m => m.1.Valid)
        (fun g a b ha hb => (hMStep g a ha b hb).1) _ _ (by simp [hFV s hs])
    have hOBack (s : LownerIndexBand × List ℤ) (hs : s ∈ floors) (m : LownerIndexBand × List Bool)
        (hm : m ∈ masks s) (q : LownerFormulaIndex) (hq : q ∈ nextMask s m) (hActive : active q = true) :
        mp m = true := by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      obtain ⟨c, hc, hp⟩ := armFold_active_back _ lownerOrderStep (fun z => z.1.Valid) op hOStep
        _ (by simp [hMaskV s hs m hm]) b hb hActive
      obtain rfl := List.mem_singleton.mp hc
      exact hp
    apply armFilter_flat_map_one floors nextFloor fp active ?_ ?_ hFOne
    · intro s hs q hq hActive
      obtain ⟨m, hm, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨c, hc, hp⟩ := armFold_active_back _ lownerMaskStep (fun z => z.1.Valid) mp hMStep
        _ (by simp [hFV s hs]) m hm (hOBack s hs m hm q hq hActive)
      obtain rfl := List.mem_singleton.mp hc
      exact hp
    · intro s hs
      refine armFilter_flat_map_one (masks s) (nextMask s) mp active (hOBack s hs) ?_ ?_
      · intro m hm
        dsimp only [nextMask]
        rw [List.filter_map, List.length_map]
        exact armFold_active_one _ lownerOrderStep (fun z => z.1.Valid) op hOStep
          (fun g a ha => armInsert_active_one x g [] a.2 a.1 ha)
          _ (by simp [hMaskV s hs m hm]) (by simp [List.filter_cons] <;> split <;> simp)
      · exact armFold_active_one tests lownerMaskStep (fun z => z.1.Valid) mp hMStep
          (fun g a ha => armMaskStep_one g a ha x)
          [(s.1, [])] (by simp [hFV s hs]) (by simp [List.filter_cons] <;> split <;> simp)
  · simp

private theorem armLiveIndex_active_at (lo hi x : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (hx : 0 < x) (i : LownerFormulaIndex)
    (hIndex : i ∈ lownerLiveIndices lo hi sources tests) (hAt : i.band.Contains x) :
    (lownerLiveIndices lo hi sources tests).filter (fun q => decide (q.band.Contains x)) = [i] := by
  have hWidth := armLiveIndex_active_one lo hi x sources tests hx
  have hMem : i ∈ (lownerLiveIndices lo hi sources tests).filter (fun q => decide (q.band.Contains x)) :=
    List.mem_filter.mpr ⟨hIndex, decide_eq_true hAt⟩
  cases he : (lownerLiveIndices lo hi sources tests).filter (fun q => decide (q.band.Contains x)) with
  | nil => simp [he] at hMem
  | cons j tail =>
    have hz : tail = [] := List.eq_nil_of_length_eq_zero (by
      rw [he, List.length_cons] at hWidth
      omega)
    subst tail
    have hj : i = j := by simpa only [he, List.mem_singleton] using hMem
    subst j
    rfl

private theorem armReachGroups_sum (indices : List LownerFormulaIndex)
    (F : List Bool → LownerFormulaIndex → ℝ) :
    ((lownerReachGroups indices).map fun g => (g.2.map (F g.1)).sum).sum =
      (indices.map fun i => F i.reached i).sum := by
  let total (groups : List (List Bool × List LownerFormulaIndex)) :=
    (groups.map fun group => (group.2.map (F group.1)).sum).sum
  have hInsert (i : LownerFormulaIndex) (groups : List (List Bool × List LownerFormulaIndex)) :
      total (insertReachGroup i groups) = F i.reached i + total groups := by
    induction groups with
    | nil => simp [insertReachGroup, total]
    | cons group groups ih =>
      rcases group with ⟨mask, js⟩
      by_cases h : mask = i.reached
      · simp [insertReachGroup, total, h, add_assoc]
      · have hh : total (insertReachGroup i ((mask, js) :: groups)) =
            (js.map (F mask)).sum + total (insertReachGroup i groups) := by
          rw [insertReachGroup, if_neg h]
          rfl
        rw [hh, ih]
        change _ = F i.reached i + ((js.map (F mask)).sum + total groups)
        abel
  change total (lownerReachGroups indices) = _
  induction indices with
  | nil => rfl
  | cons i is ih =>
    change total (insertReachGroup i (lownerReachGroups is)) = _
    rw [hInsert, ih]
    rfl

private def armReachIndexMaximum (a : LownerArmClass) (mask : List Bool)
    (i : LownerFormulaIndex) : GExpr :=
  let reached := lownerReachedLabels (armHigherHeads a) mask
  let depth := lownerReachedDepth a.terms reached
  if depth = 0 then armGZero else
    let sources := lownerDepthPrefixes a.prefixes reached depth
    let view := lownerReachedCutView i.groups [0, 1] reached
    armGMax (armGIndexForms (armHigherDebit a depth) {i with groups := view} view
      a.periods reached sources)

/-- The unique reached index supplies the exact raw finite maximum in the
interior of the signed higher-order expression. -/
theorem armGExpr_higher_body_maximum (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hHigher : D.collectedTerms.all (fun t => t.2.1 == 1) = false) (x : ℚ) (hx : 0 < x)
    (i : LownerFormulaIndex) :
    let a := lownerArmClass D M u
    x ∉ armHigherFormulaTieSites a →
    i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts (armHigherTests a) →
    i.band.Contains x →
    (armGExpr D M u).cont (x : ℝ) = (armReachIndexMaximum a i.reached i).cont (x : ℝ) := by
  dsimp only
  intro hSites hi hAt
  let a := lownerArmClass D M u
  let inds := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts (armHigherTests a)
  let F (mask : List Bool) (j : LownerFormulaIndex) :=
    if j.band.Contains x then (armReachIndexMaximum a mask j).cont (x : ℝ) else 0
  let E (group : List Bool × List LownerFormulaIndex) : GExpr :=
    let reached := lownerReachedLabels (armHigherHeads a) group.1
    let depth := lownerReachedDepth a.terms reached
    if depth = 0 then armGZero else
      let sources := lownerDepthPrefixes a.prefixes reached depth
      armGSum (group.2.map fun i =>
        let view := lownerReachedCutView i.groups [0, 1] reached
        armGIndex a (armHigherDebit a depth) {i with groups := view} view reached sources)
  have hGroup (group : List Bool × List LownerFormulaIndex) (hg : group ∈ armHigherGroups a) :
      (E group).cont (x : ℝ) = (group.2.map (F group.1)).sum := by
    let reached := lownerReachedLabels (armHigherHeads a) group.1
    let depth := lownerReachedDepth a.terms reached
    let sources := lownerDepthPrefixes a.prefixes reached depth
    let view (j : LownerFormulaIndex) := lownerReachedCutView j.groups [0, 1] reached
    let expr (j : LownerFormulaIndex) :=
      armGIndex a (armHigherDebit a depth) {j with groups := view j} (view j) reached sources
    change (if depth = 0 then armGZero else armGSum (group.2.map expr)).cont (x : ℝ) = _
    by_cases hd : depth = 0
    · rw [ite_eq_left hd, armGZero_cont]
      suffices ∀ xs : List LownerFormulaIndex, (xs.map (F group.1)).sum = 0 by
        exact (this group.2).symm
      intro xs
      induction xs with
      | nil => rfl
      | cons j xs ih =>
        have hz : F group.1 j = 0 := by
          unfold F armReachIndexMaximum
          have hh : lownerReachedDepth a.terms (lownerReachedLabels (armHigherHeads a) group.1) = 0 := hd
          rw [ite_eq_left hh, armGZero_cont]
          split <;> rfl
        simp only [List.map_cons, List.sum_cons, hz, ih, zero_add]
    rw [ite_eq_right hd]
    have hOne (j : LownerFormulaIndex) (hj : j ∈ group.2) : (expr j).cont (x : ℝ) = F group.1 j := by
      have hGuard := armGIndexGuard_live_at a (armHigherTests a) j
        (lownerReachGroups_mem _ _ _ hg hj) (x : ℝ) (Rat.cast_pos.mpr hx) (by
          intro g hg' he
          apply hSites
          rw [Rat.cast_injective he]
          apply List.mem_toFinset.mpr
          apply List.mem_cons_of_mem
          apply List.mem_cons_of_mem
          refine List.mem_map.mpr ⟨g, List.mem_append_right _
            (List.mem_flatMap.mpr ⟨group, hg, ?_⟩), rfl⟩
          unfold armHigherGroupAtoms
          rw [ite_eq_right hd]
          exact List.mem_flatMap.mpr ⟨j, hj, List.mem_append_left _ hg'⟩)
      have he : (armGIndexGuard a j).cont [] (x : ℝ) ↔ j.band.Contains x :=
        hGuard.trans (by simp only [armBandAt, LownerIndexBand.Contains, Rat.cast_lt])
      unfold F armReachIndexMaximum
      rw [ite_eq_right hd]
      change (if (armGIndexGuard a j).cont [] (x : ℝ) then _ else armGZero.cont (x : ℝ)) = _
      rw [he, armGZero_cont] <;> rfl
    suffices ∀ xs : List LownerFormulaIndex, (∀ j ∈ xs, j ∈ group.2) →
        (armGSum (xs.map expr)).cont (x : ℝ) = (xs.map (F group.1)).sum by
      exact this group.2 (fun _ h => h)
    intro xs
    induction xs with
    | nil =>
      intro _
      exact armGZero_cont _
    | cons j xs ih =>
      intro hSub
      change (expr j).cont (x : ℝ) + (armGSum (xs.map expr)).cont (x : ℝ) =
        F group.1 j + (xs.map (F group.1)).sum
      rw [hOne j (hSub j List.mem_cons_self), ih (fun j hj => hSub j (List.mem_cons_of_mem _ hj))]
  have hSum (xs : List (List Bool × List LownerFormulaIndex))
      (hSub : ∀ g ∈ xs, g ∈ armHigherGroups a) :
      (armGSum (xs.map E)).cont (x : ℝ) = (xs.map fun g => (g.2.map (F g.1)).sum).sum := by
    induction xs with
    | nil => exact armGZero_cont _
    | cons g xs ih =>
      change (E g).cont (x : ℝ) + (armGSum (xs.map E)).cont (x : ℝ) =
        (g.2.map (F g.1)).sum + (xs.map fun g => (g.2.map (F g.1)).sum).sum
      rw [hGroup g (hSub g List.mem_cons_self), ih (fun g hg => hSub g (List.mem_cons_of_mem _ hg))]
  have hLow : (armGLow (min a.lowerEnd a.upperEnd)
      (armHigherDebit a (lownerTermDepth a.terms))).cont (x : ℝ) = 0 := by
    have hLe := (min_le_left a.lowerEnd a.upperEnd).trans
      ((lownerLiveIndices_band_bounds _ _ _ _ _ hi).2.1.trans hAt.1.le)
    have hWindow : ¬ (armGWindow 0 (min a.lowerEnd a.upperEnd)).cont [] (x : ℝ) :=
      fun h => (not_lt_of_ge (Rat.cast_le.mpr hLe)) ((armGWindow_at _ _ _).mp h).2
    change (if (armGWindow 0 (min a.lowerEnd a.upperEnd)).cont [] (x : ℝ) then _
      else armGZero.cont (x : ℝ)) = _
    rw [ite_eq_right hWindow, armGZero_cont]
  have hActive := armLiveIndex_active_at a.lowerEnd a.upperEnd x a.cuts (armHigherTests a) hx i hi hAt
  have hFiltered (xs : List LownerFormulaIndex) :
      (xs.map fun j => F j.reached j).sum =
        ((xs.filter fun j => decide (j.band.Contains x)).map
          (fun j => (armReachIndexMaximum a j.reached j).cont (x : ℝ))).sum := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      by_cases hj : j.band.Contains x <;> simp [F, hj, ← ih]
  simp only [armGExpr, hHigher, Bool.false_eq_true, ite_false]
  change (armGLow (min a.lowerEnd a.upperEnd)
      (armHigherDebit a (lownerTermDepth a.terms))).cont (x : ℝ) +
    (armGSum ((armHigherGroups a).map E)).cont (x : ℝ) = _
  rw [hLow, zero_add, hSum _ (fun _ h => h), armReachGroups_sum inds F, hFiltered, hActive]
  simp [a]

#print axioms armGExpr_higher_body_maximum

private theorem armGHigher_outside_value (a : LownerArmClass) (x : ℚ)
    (hOutside : ¬ (a.lowerEnd < x ∧ x < a.upperEnd)) :
    (armGHigher a).cont (x : ℝ) =
      (armGLow (min a.lowerEnd a.upperEnd) (armHigherDebit a (lownerTermDepth a.terms))).cont
        (x : ℝ) := by
  let E (group : List Bool × List LownerFormulaIndex) : GExpr :=
    let reached := lownerReachedLabels (armHigherHeads a) group.1
    let depth := lownerReachedDepth a.terms reached
    if depth = 0 then armGZero else
      let sources := lownerDepthPrefixes a.prefixes reached depth
      armGSum (group.2.map fun i =>
        let view := lownerReachedCutView i.groups [0, 1] reached
        armGIndex a (armHigherDebit a depth) {i with groups := view} view reached sources)
  have hGuard (i : LownerFormulaIndex) : ¬ (armGIndexGuard a i).cont [] (x : ℝ) := by
    intro h
    have hWindow : (armGWindow a.lowerEnd a.upperEnd).cont [] (x : ℝ) := h.1
    exact hOutside (by exact_mod_cast (armGWindow_at _ _ _).mp hWindow)
  have hGroup (group : List Bool × List LownerFormulaIndex) : (E group).cont (x : ℝ) = 0 := by
    let reached := lownerReachedLabels (armHigherHeads a) group.1
    let depth := lownerReachedDepth a.terms reached
    let sources := lownerDepthPrefixes a.prefixes reached depth
    let F (i : LownerFormulaIndex) :=
      let view := lownerReachedCutView i.groups [0, 1] reached
      armGIndex a (armHigherDebit a depth) {i with groups := view} view reached sources
    have hF (i : LownerFormulaIndex) : (F i).cont (x : ℝ) = 0 := by
      change (if (armGIndexGuard a i).cont [] (x : ℝ) then _ else armGZero.cont (x : ℝ)) = 0
      rw [ite_eq_right (hGuard i), armGZero_cont]
    have hSum (xs : List LownerFormulaIndex) :
        (armGSum (xs.map F)).cont (x : ℝ) = 0 := by
      induction xs with
      | nil => exact armGZero_cont _
      | cons i xs ih =>
        change (F i).cont (x : ℝ) + (armGSum (xs.map F)).cont (x : ℝ) = 0
        rw [hF, ih, add_zero]
    change (if depth = 0 then armGZero else armGSum (group.2.map F)).cont (x : ℝ) = 0
    split
    · exact armGZero_cont _
    · exact hSum group.2
  have hTotal (xs : List (List Bool × List LownerFormulaIndex)) :
      (armGSum (xs.map E)).cont (x : ℝ) = 0 := by
    induction xs with
    | nil => exact armGZero_cont _
    | cons group xs ih =>
      change (E group).cont (x : ℝ) + (armGSum (xs.map E)).cont (x : ℝ) = 0
      rw [hGroup, ih, add_zero]
  change _ + (armGSum ((armHigherGroups a).map E)).cont (x : ℝ) = _
  rw [hTotal, add_zero] <;> rfl

/-- The higher-order low strip is charged at the global collected order. -/
theorem armGExpr_higher_low_value (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hHigher : D.collectedTerms.all (fun t => t.2.1 == 1) = false)
    (x : ℚ) (hx : 0 < x) :
    let a := lownerArmClass D M u
    x < min a.lowerEnd a.upperEnd →
    (armGExpr D M u).cont (x : ℝ) =
      -((lownerTermDepth a.terms : ℝ) + 1) * (1 + (a.sigma : ℝ)) := by
  dsimp only
  intro hLo
  let a := lownerArmClass D M u
  simp only [armGExpr, hHigher, Bool.false_eq_true, ite_false]
  rw [armGHigher_outside_value a x
    (fun h => ((lt_min_iff.mp hLo).1).not_gt h.1)]
  have hWindow := (armGWindow_at 0 (min a.lowerEnd a.upperEnd) (x : ℝ)).mpr
    (by exact_mod_cast (show 0 < x ∧ x < min a.lowerEnd a.upperEnd from ⟨hx, hLo⟩))
  change (if (armGWindow 0 (min a.lowerEnd a.upperEnd)).cont [] (x : ℝ)
    then (armGLine ⟨armHigherDebit a (lownerTermDepth a.terms), 0⟩).cont (x : ℝ)
    else armGZero.cont (x : ℝ)) = _
  rw [ite_eq_left hWindow, armGLine_cont]
  simp [armFormAt, a] <;> ring

/-- Above the physical end of the higher class every term has zero density. -/
theorem armGExpr_higher_upper_value (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hHigher : D.collectedTerms.all (fun t => t.2.1 == 1) = false) (x : ℚ) :
    let a := lownerArmClass D M u
    a.upperEnd ≤ x → (armGExpr D M u).cont (x : ℝ) = 0 := by
  dsimp only
  intro hHi
  let a := lownerArmClass D M u
  simp only [armGExpr, hHigher, Bool.false_eq_true, ite_false]
  rw [armGHigher_outside_value a x (fun h => (not_lt_of_ge hHi) h.2)]
  change (if (armGWindow 0 (min a.lowerEnd a.upperEnd)).cont [] (x : ℝ) then _
    else armGZero.cont (x : ℝ)) = _
  have hWindow : ¬ (armGWindow 0 (min a.lowerEnd a.upperEnd)).cont [] (x : ℝ) := by
    intro h
    have hle : min a.lowerEnd a.upperEnd ≤ x := (min_le_right _ _).trans hHi
    exact (not_lt_of_ge (Rat.cast_le.mpr hle)) ((armGWindow_at _ _ _).mp h).2
  rw [ite_eq_right hWindow, armGZero_cont]

#print axioms armGExpr_higher_low_value
#print axioms armGExpr_higher_upper_value

#print axioms armGExpr_simple_low_value
#print axioms armGExpr_simple_upper_value
#print axioms armGExpr_simple_body_value

end CatalanCore.Uniform.Content.Generic.UR
