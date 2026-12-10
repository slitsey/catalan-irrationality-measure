module

public import CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityClip
public import Mathlib.Data.List.Sigma
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter MeasureTheory HOL
open scoped Classical

private def armBandAt (b : LownerIndexBand) (x : ℝ) : Prop :=
  ((b.interval.lower.toRat : ℝ) < x ∧ x < (b.interval.upper.toRat : ℝ))

private theorem armBand_live_of_point (b : LownerIndexBand) (h : b.Valid) (x : ℝ)
    (hx : armBandAt b x) : b.interval.live = true := by
  exact (RootFraction.toRat_lt _ _ h.1 h.2).mpr (Rat.cast_lt.mp (hx.1.trans hx.2))

private theorem armBand_restrict_at (b : LownerIndexBand) (h : b.Valid) (g : RootAtom) (x : ℝ) :
    armBandAt (b.restrict g) x ↔ armBandAt b x ∧ g.toScaledInt.interior x :=
  RootIntInterval.restrict_mem_iff b.interval g.toScaledInt h.1 h.2 x

private theorem armRestrict_member {P : LownerIndexBand → Prop}
    (step : ∀ b, P b → ∀ g, P (b.restrict g))
    {b out : LownerIndexBand} (hb : P b) (g : RootAtom)
    (hm : out ∈ (b.restrict? g).toList) : P out := by
  by_cases h : (b.restrict g).interval.live = true
  · have he : out = b.restrict g := by simpa [LownerIndexBand.restrict?, h] using hm
    exact he.symm ▸ step b hb g
  · simp [LownerIndexBand.restrict?, h] at hm

private theorem armRestrict_fold {P : LownerIndexBand → Prop}
    (step : ∀ b, P b → ∀ g, P (b.restrict g)) (gs : List RootAtom)
    (b : LownerIndexBand) (hb : P b) :
    P (gs.foldl LownerIndexBand.restrict b) := by
  induction gs generalizing b with
  | nil => exact hb
  | cons g gs ih => exact ih _ (step b hb g)

private theorem armInsert_preserves {P : LownerIndexBand → Prop}
    (step : ∀ b, P b → ∀ g, P (b.restrict g))
    (g : LownerCutGroup) (pre groups : List LownerCutGroup) (b : LownerIndexBand)
    (hb : P b) (out : LownerIndexBand × List LownerCutGroup)
    (hm : out ∈ lownerInsertOrder g pre b groups) : P out.1 := by
  induction groups generalizing pre b with
  | nil =>
    have he : out = (b, pre.reverseAux [g]) := by simpa [lownerInsertOrder] using hm
    exact he.symm ▸ hb
  | cons a rest ih =>
    simp only [lownerInsertOrder, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with ⟨next, hm, rfl⟩ | ⟨next, hn, hm⟩
    · exact armRestrict_member step hb _ hm
    · exact ih (a :: pre) next (armRestrict_member step hb _ hn) hm

private theorem armFold_invariant {α β : Type} (f : α → β → List β) (P : β → Prop)
    (step : ∀ a b out, P b → out ∈ f a b → P out)
    (xs : List α) (start : List β) (hs : ∀ b ∈ start, P b) :
    ∀ b ∈ xs.foldl (fun acc a => acc.flatMap (f a)) start, P b := by
  induction xs generalizing start with
  | nil => exact hs
  | cons a xs ih =>
    apply ih
    intro b hb
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp hb
    exact step a c b (hs c hc) he

private theorem armMaskOrder_preserves {P : LownerIndexBand → Prop}
    (step : ∀ b, P b → ∀ g, P (b.restrict g))
    (tests : List RootAtom) (floorBand maskBand : LownerIndexBand) (flags : List Bool)
    (hFloorBand : P floorBand)
    (hMask : (maskBand, flags) ∈ tests.foldl
      (fun states g => states.flatMap (lownerMaskStep g)) [(floorBand, [])])
    (groups : List LownerCutGroup) (out : LownerIndexBand × List LownerCutGroup)
    (hOrd : out ∈ groups.foldl
      (fun states g => states.flatMap (lownerOrderStep g)) [(maskBand, [])]) : P out.1 := by
  have hMaskStep (g : RootAtom) (b out : LownerIndexBand × List Bool)
      (hb : P b.1) (hm : out ∈ lownerMaskStep g b) : P out.1 := by
    simp only [lownerMaskStep, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨_, hb', rfl⟩ | ⟨_, hb', rfl⟩
    · exact armRestrict_member step hb g hb'
    · exact armRestrict_member step hb (lownerOppositeGuard g) hb'
  have hMaskBand := armFold_invariant lownerMaskStep (fun b => P b.1) hMaskStep
    tests [(floorBand, [])] (by simp [hFloorBand]) (maskBand, flags) hMask
  exact armFold_invariant lownerOrderStep (fun b => P b.1)
    (fun g b out hb hm => armInsert_preserves step g [] b.2 b.1 hb out hm)
    groups [(maskBand, [])] (by simp [hMaskBand]) out hOrd

private theorem armLiveBand_preserves (lo hi : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (i : LownerFormulaIndex)
    (hm : i ∈ lownerLiveIndices lo hi sources tests) (P : LownerIndexBand → Prop)
    (hs : P (LownerIndexBand.start lo hi))
    (step : ∀ b, P b → ∀ g, P (b.restrict g)) : P i.band := by
  unfold lownerLiveIndices at hm
  split at hm
  · simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨⟨floorBand, floors⟩, hf, ⟨maskBand, flags⟩, hMask, ⟨_, _⟩, hOrd, rfl⟩ := hm
    have hFloor (s : LownerCutSource) (b out : LownerIndexBand × List ℤ)
        (hb : P b.1) (hm : out ∈ lownerFloorStep s b) : P out.1 := by
      rcases b with ⟨b, floors⟩
      unfold lownerFloorStep at hm
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
      exact armRestrict_fold step (s.floorGuards k) b hb
    have hFloorBand := armFold_invariant lownerFloorStep (fun b => P b.1) hFloor
      sources [(LownerIndexBand.start lo hi, [])] (by simp [hs]) (floorBand, floors) hf
    exact armMaskOrder_preserves step tests floorBand maskBand flags hFloorBand hMask _ _ hOrd
  · simp at hm

private theorem armRestrict_fold_guards (gs : List RootAtom) (b : LownerIndexBand) :
    (gs.foldl LownerIndexBand.restrict b).guards = gs.reverse ++ b.guards := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih =>
    simp [List.foldl_cons, ih, LownerIndexBand.restrict, List.reverse_cons, List.append_assoc]

private def ArmRecordedFloorGuards (used : List LownerCutSource)
    (state : LownerIndexBand × List ℤ) : Prop :=
  used.length = state.2.length ∧
    ∀ t ∈ used.zip state.2, ∀ g ∈ t.1.floorGuards t.2, g ∈ state.1.guards

private theorem armFloorStep_guard (s : LownerCutSource) (used : List LownerCutSource)
    (b out : LownerIndexBand × List ℤ) (hs : ArmRecordedFloorGuards used b)
    (hm : out ∈ lownerFloorStep s b) : ArmRecordedFloorGuards (s :: used) out := by
  rcases b with ⟨b, floors⟩
  unfold lownerFloorStep at hm
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
  refine ⟨by simpa using hs.1, ?_⟩
  intro t ht g hg
  rw [armRestrict_fold_guards, List.mem_append]
  rcases List.mem_cons.mp ht with rfl | ht
  · exact Or.inl (List.mem_reverse.mpr hg)
  · exact Or.inr (hs.2 t ht g hg)

private theorem armFloorFold_guard (todo used : List LownerCutSource)
    (states : List (LownerIndexBand × List ℤ))
    (hs : ∀ b ∈ states, ArmRecordedFloorGuards used b) :
    ∀ out ∈ todo.foldl (fun acc s => acc.flatMap (lownerFloorStep s)) states,
      ArmRecordedFloorGuards (todo.reverse ++ used) out := by
  induction todo generalizing states used with
  | nil => simpa using hs
  | cons s todo ih =>
    have hNext : ∀ out ∈ states.flatMap (lownerFloorStep s), ArmRecordedFloorGuards (s :: used) out := by
      intro out ho
      obtain ⟨b, hb, hmem⟩ := List.mem_flatMap.mp ho
      exact armFloorStep_guard s used b out (hs b hb) hmem
    simpa [List.reverse_cons, List.append_assoc] using
      (ih (s :: used) (states.flatMap (lownerFloorStep s)) hNext)

/-- Each reciprocal floor stored by a live index carries the two corresponding
affine tests in the index's exact guard list. -/
theorem armLiveIndex_floorGuard_mem (lo hi : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (i : LownerFormulaIndex)
    (hm : i ∈ lownerLiveIndices lo hi sources tests) :
    ∀ t ∈ sources.zip i.floors, ∀ g ∈ t.1.floorGuards t.2, g ∈ i.band.guards := by
  unfold lownerLiveIndices at hm
  split at hm
  · simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨⟨floorBand, floors⟩, hf, ⟨maskBand, flags⟩, hMask, ⟨_, _⟩, hOrd, rfl⟩ := hm
    have hs : ∀ b ∈ [(LownerIndexBand.start lo hi, [])], ArmRecordedFloorGuards [] b := by
      intro b hb
      have he := List.mem_singleton.mp hb
      subst b
      simp [ArmRecordedFloorGuards]
    have hFloor : ArmRecordedFloorGuards sources.reverse (floorBand, floors) := by
      simpa only [List.append_nil] using (armFloorFold_guard sources [] _ hs _ hf)
    have hZip : (sources.reverse.zip floors).reverse = sources.zip floors.reverse := by
      simpa [List.zip] using (List.reverse_zipWith (f := Prod.mk) hFloor.1)
    intro t ht g hg
    have hp : t ∈ sources.reverse.zip floors := by
      rw [← hZip] at ht
      exact List.mem_reverse.mp ht
    exact armMaskOrder_preserves (P := fun b => g ∈ b.guards)
      (fun b hb a => List.mem_cons_of_mem a hb) tests floorBand maskBand flags
      (hFloor.2 t hp g hg) hMask _ _ hOrd
  · simp at hm

private theorem armLiveBand_clip (lo hi : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (i : LownerFormulaIndex)
    (hm : i ∈ lownerLiveIndices lo hi sources tests) :
    i.band.interval = guardedClip lo hi i.band.guards.reverse := by
  apply armLiveBand_preserves lo hi sources tests i hm
    (fun b => b.interval = guardedClip lo hi b.guards.reverse) rfl
  intro b hb g
  simpa only [LownerIndexBand.restrict, List.reverse_cons, guardedClip,
    List.foldl_append, List.foldl_cons, List.foldl_nil] using
      congrArg (fun a : RootIntInterval => a.restrict g.toScaledInt) hb

private theorem armLiveBand_at (lo hi : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (i : LownerFormulaIndex)
    (hm : i ∈ lownerLiveIndices lo hi sources tests) (x : ℝ) :
    armBandAt i.band x ↔
      (lo : ℝ) < x ∧ x < (hi : ℝ) ∧
        ∀ g ∈ i.band.guards, g.toScaledInt.interior x := by
  unfold armBandAt
  rw [armLiveBand_clip lo hi sources tests i hm]
  simpa only [Set.mem_Ioo, List.mem_reverse, and_assoc] using
    GuardedDensity.guardedClip_mem lo hi i.band.guards.reverse x

private theorem armScaledInterior_holds (g : RootAtom) (x : ℝ)
    (h : g.toScaledInt.interior x) : g.holds x := by
  rcases (GuardedDensity.scaledAtom_interior g x).mp h with hpos | ⟨hs, hi, hf⟩
  · cases hStrict : g.strict
    · simpa [RootAtom.holds, hStrict] using hpos.le
    · simpa [RootAtom.holds, hStrict] using hpos
  · simp [RootAtom.holds, hs, hi, hf]

private theorem armSourceFloor_of_guards (s : LownerCutSource) (k : ℤ) (x : ℝ) (hx : 0 < x)
    (h : ∀ g ∈ s.floorGuards k, g.toScaledInt.interior x) :
    (armGSourceFloor s).cont [] x = k := by
  have hlo := armScaledInterior_holds (lownerLessForm lownerBottomForm (s.cut k) false) x
    (h _ List.mem_cons_self)
  have hhi := armScaledInterior_holds (lownerLessForm (s.cut k) lownerTopForm) x
    (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let y : ℝ := ((s.slope : ℝ) - (k : ℝ)) * x + s.intercept
  have hy0 : 0 ≤ y := by
    simpa [y, RootAtom.holds, lownerLessForm, lownerBottomForm,
      LownerCutSource.cut, Rat.cast_sub] using hlo
  have hyx : y < x := by
    have hu : 0 < (1 - ((s.slope : ℝ) - (k : ℝ))) * x - s.intercept := by
      simpa [RootAtom.holds, lownerLessForm, lownerTopForm, LownerCutSource.cut,
        Rat.cast_sub, sub_eq_add_neg] using hhi
    dsimp [y]
    linarith only [hu, sub_mul (1 : ℝ) ((s.slope : ℝ) - k) x]
  have hy : ((s.slope : ℝ) + (s.intercept : ℝ) * x⁻¹ - (k : ℝ)) * x = y := by
    dsimp [y]
    field_simp [hx.ne'] <;> ring
  rw [armGSourceFloor_cont, Int.floor_eq_iff]
  constructor
  · have hh0 : 0 ≤ ((s.slope : ℝ) + (s.intercept : ℝ) * x⁻¹ - (k : ℝ)) * x := by
      rw [hy]
      exact hy0
    have hh := (mul_nonneg_iff_of_pos_right hx).mp hh0
    linarith only [hh]
  · have hh : ((s.slope : ℝ) + (s.intercept : ℝ) * x⁻¹ - (k : ℝ)) * x < 1 * x := by
      rw [hy, one_mul]
      exact hyx
    have hh' := (mul_lt_mul_iff_of_pos_right hx).mp hh
    linarith only [hh']

/-- The exact reciprocal floor evaluation recovers the integer stored in a
live index at every positive point of its open band. -/
theorem armLiveIndex_floor_at (lo hi : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (i : LownerFormulaIndex)
    (hm : i ∈ lownerLiveIndices lo hi sources tests) (x : ℝ) (hx : 0 < x)
    (hAt : (i.band.interval.lower.toRat : ℝ) < x ∧ x < (i.band.interval.upper.toRat : ℝ)) :
    ∀ t ∈ sources.zip i.floors, (armGSourceFloor t.1).cont [] x = t.2 := by
  intro t ht
  refine armSourceFloor_of_guards t.1 t.2 x hx fun g hg => ?_
  exact ((armLiveBand_at lo hi sources tests i hm x).mp hAt).2.2 g
    (armLiveIndex_floorGuard_mem lo hi sources tests i hm t ht g hg)

private def armWinnerTest (i : ℕ) (f : Form) (x : ℝ) (candidate : ℕ × Form) : Prop :=
  candidate.1 ≠ i → (lownerLessForm candidate.2 f (candidate.1 < i)).toScaledInt.interior x

/-- Being in the clipped band is exactly satisfying every oriented candidate
comparison in the index's open band. -/
private theorem armWinnerBand_at (i : ℕ) (f : Form) (x : ℝ)
    (ordered : List (ℕ × Form)) (b : LownerIndexBand) (hB : b.Valid) :
    (∃ active, lownerWinningBand i f b ordered = some active ∧ armBandAt active x) ↔
      armBandAt b x ∧ ∀ a ∈ ordered, armWinnerTest i f x a := by
  induction ordered generalizing b with
  | nil =>
    simp [lownerWinningBand]
  | cons a ordered ih =>
    rcases a with ⟨j, other⟩
    by_cases hji : j = i
    · simp only [lownerWinningBand, if_pos hji]
      rw [ih b hB]
      constructor
      · rintro ⟨hAt, hRest⟩
        refine ⟨hAt, fun a ha => ?_⟩
        rcases List.mem_cons.mp ha with he | ha
        · subst a
          exact fun hn => (hn hji).elim
        · exact hRest a ha
      · rintro ⟨hAt, hRest⟩
        exact ⟨hAt, fun a ha => hRest a (List.mem_cons_of_mem _ ha)⟩
    · let atom := lownerLessForm other f (j < i)
      let next := b.restrict atom
      have hNext := b.valid_restrict hB atom
      have hAt := armBand_restrict_at b hB atom x
      by_cases hLive : next.interval.live = true
      · simp only [lownerWinningBand, if_neg hji, LownerIndexBand.restrict?,
          if_pos (show (b.restrict (lownerLessForm other f (j < i))).interval.live = true from hLive),
          Option.bind_some]
        change (∃ active, lownerWinningBand i f next ordered = some active ∧ armBandAt active x) ↔ _
        rw [ih next hNext, hAt]
        constructor
        · rintro ⟨⟨hAtB, hFirst⟩, hRest⟩
          refine ⟨hAtB, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with he | ha
          · subst a
            exact fun _ => hFirst
          · exact hRest a ha
        · rintro ⟨hAtB, hRest⟩
          exact ⟨⟨hAtB, hRest _ List.mem_cons_self hji⟩,
            fun a ha => hRest a (List.mem_cons_of_mem _ ha)⟩
      · simp only [lownerWinningBand, if_neg hji, LownerIndexBand.restrict?,
          if_neg (show (b.restrict (lownerLessForm other f (j < i))).interval.live ≠ true from hLive)]
        change (∃ active : LownerIndexBand,
          (none : Option LownerIndexBand) = some active ∧ armBandAt active x) ↔ _
        simp only [reduceCtorEq, false_and, exists_false, false_iff]
        rintro ⟨hAtB, hRest⟩
        have hHead : (j, other) ∈ (j, other) :: ordered := List.mem_cons_self
        have hFirst : atom.toScaledInt.interior x := hRest (j, other) hHead hji
        have hn : armBandAt (b.restrict atom) x := hAt.mpr ⟨hAtB, hFirst⟩
        exact hLive (armBand_live_of_point (b.restrict atom) hNext x hn)

private def armFormAt (f : Form) (x : ℝ) : ℝ := (f.u : ℝ) + (f.v : ℝ) * x

private theorem armGLine_cont (f : Form) (x : ℝ) : (armGLine f).cont x = armFormAt f x := by
  simp [armGLine, GExpr.cont, GExpr.contAt,
    GuardedDensity.Coeff.eval, GuardedDensity.ICoeff.eval, armFormAt]

private theorem armGMax_first (forms : List Form) (hn : forms ≠ []) (x : ℝ) :
    ∃ (i : ℕ) (f : Form), forms[i]? = some f ∧ (armGMax forms).cont x = armFormAt f x ∧
      ∀ (j : ℕ) (g : Form), forms[j]? = some g →
        if j < i then armFormAt g x < armFormAt f x else armFormAt g x ≤ armFormAt f x := by
  induction forms with
  | nil => exact (hn rfl).elim
  | cons f rest ih =>
    cases rest with
    | nil =>
      refine ⟨0, f, rfl, armGLine_cont f x, ?_⟩
      intro j g hg
      cases j with
      | zero =>
        have h : f = g := by simpa using hg
        subst g
        simp
      | succ j => simp at hg
    | cons a rest =>
      obtain ⟨k, w, hw, hval, hbest⟩ := ih (List.cons_ne_nil a rest)
      have hmax : (armGMax (f :: a :: rest)).cont x =
          max (armFormAt f x) (armFormAt w x) := by
        change max ((armGLine f).cont x) ((armGMax (a :: rest)).cont x) = _
        rw [armGLine_cont, hval]
      by_cases h : armFormAt w x ≤ armFormAt f x
      · refine ⟨0, f, rfl, hmax.trans (max_eq_left h), ?_⟩
        intro j g hg
        cases j with
        | zero =>
          have hfg : f = g := by simpa using hg
          subst g
          simp
        | succ j =>
          have hg' : (a :: rest)[j]? = some g := by simpa using hg
          have hgw : armFormAt g x ≤ armFormAt w x := by
            have hb := hbest j g hg'
            split at hb
            · exact hb.le
            · exact hb
          simpa using hgw.trans h
      · have hlt := lt_of_not_ge h
        refine ⟨k + 1, w, by simpa using hw, hmax.trans (max_eq_right hlt.le), ?_⟩
        intro j g hg
        cases j with
        | zero =>
          have hfg : f = g := by simpa using hg
          subst g
          simpa using hlt
        | succ j =>
          have hg' : (a :: rest)[j]? = some g := by simpa using hg
          simpa only [Nat.succ_eq_add_one, Nat.add_lt_add_iff_right] using hbest j g hg'

private theorem armLessForm_holds (f g : Form) (strict : Bool) (x : ℝ) :
    (lownerLessForm f g strict).holds x ↔
      if strict then armFormAt f x < armFormAt g x else armFormAt f x ≤ armFormAt g x := by
  cases strict <;>
    simp [lownerLessForm, RootAtom.holds, Rat.cast_sub, armFormAt, sub_mul] <;>
    constructor <;> intro h <;> linarith only [h]

private theorem armWinnerBand_ae (i : ℕ) (f : Form)
    (ordered : List (ℕ × Form)) (b : LownerIndexBand) (hB : b.Valid) :
    ∀ᵐ x : ℝ, (∃ active, lownerWinningBand i f b ordered = some active ∧ armBandAt active x) ↔
      armBandAt b x ∧ ∀ a ∈ ordered, a.1 ≠ i →
        if a.1 < i then armFormAt a.2 x < armFormAt f x else armFormAt a.2 x ≤ armFormAt f x := by
  have h (xs : List (ℕ × Form)) : ∀ᵐ x : ℝ, ∀ a ∈ xs,
      (lownerLessForm a.2 f (a.1 < i)).toScaledInt.interior x ↔
        if a.1 < i then armFormAt a.2 x < armFormAt f x else armFormAt a.2 x ≤ armFormAt f x := by
    induction xs with
    | nil => exact Eventually.of_forall (by simp)
    | cons a xs ih =>
      filter_upwards [GuardedDensity.scaledAtom_interior_ae (lownerLessForm a.2 f (a.1 < i)), ih] with x hx hs
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx.trans (by simpa using armLessForm_holds _ _ (decide (t.1 < i)) x)
      · exact hs _ ht
  filter_upwards [h ordered] with x hx
  rw [armWinnerBand_at i f x ordered b hB]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro ht a ha hn
    exact (hx a ha).mp (ht a ha hn)
  · intro ht a ha hn
    exact (hx a ha).mpr (ht a ha hn)

private def armOrderedForms (forms : List Form) : List (ℕ × Form) :=
  forms.zipIdx.map fun (f, i) => (i, f)

private theorem armOrderedForms_mem (forms : List Form) (i : ℕ) (f : Form) :
    (i, f) ∈ armOrderedForms forms ↔ forms[i]? = some f := by
  rw [← List.mk_mem_zipIdx_iff_getElem?]
  change (i, f) ∈ (forms.zipIdx.map Prod.swap) ↔ _
  constructor
  · intro h
    obtain ⟨⟨g, j⟩, hj, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hj
  · intro h
    exact List.mem_map.mpr ⟨(f, i), h, rfl⟩

private def armWinnerLaw (forms : List Form) (x : ℝ) (f : ℕ × Form) : Prop :=
  ∀ a ∈ armOrderedForms forms, a.1 ≠ f.1 →
    if a.1 < f.1 then armFormAt a.2 x < armFormAt f.2 x else armFormAt a.2 x ≤ armFormAt f.2 x

private theorem armWinnerLaw_unique {forms : List Form} {x : ℝ} {f g : ℕ × Form}
    (hf : f ∈ armOrderedForms forms) (hg : g ∈ armOrderedForms forms)
    (hF : armWinnerLaw forms x f) (hG : armWinnerLaw forms x g) : f = g := by
  rcases f with ⟨i, f⟩
  rcases g with ⟨j, g⟩
  by_cases hij : i = j
  · subst j
    have ha := (armOrderedForms_mem forms i f).mp hf
    have hb := (armOrderedForms_mem forms i g).mp hg
    rw [ha] at hb
    exact congrArg (i, ·) (Option.some.inj hb)
  have ha := hF (j, g) hg (Ne.symm hij)
  have hb := hG (i, f) hf hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [if_neg (not_lt_of_ge hlt.le)] at ha
    rw [if_pos hlt] at hb
    exact (not_lt_of_ge ha hb).elim
  · rw [if_pos hgt] at ha
    rw [if_neg (not_lt_of_ge hgt.le)] at hb
    exact (not_lt_of_ge hb ha).elim

private theorem armWinnerLaw_max (forms : List Form) (h : forms ≠ []) (x : ℝ) :
    ∃ f ∈ armOrderedForms forms,
      armWinnerLaw forms x f ∧ (armGMax forms).cont x = armFormAt f.2 x := by
  obtain ⟨i, f, hf, hval, hbest⟩ := armGMax_first forms h x
  refine ⟨(i, f), (armOrderedForms_mem forms i f).mpr hf, ?_, hval⟩
  intro a ha _
  exact hbest a.1 a.2 ((armOrderedForms_mem forms a.1 a.2).mp (by simpa using ha))

private def armWinnerEmit (b : LownerIndexBand) (forms : List Form) (a : ℕ × Form) :
    Option GuardedAffineInterval := do
  let active ← lownerWinningBand a.1 a.2 b (armOrderedForms forms)
  pure ⟨active.interval.lower.toRat, active.interval.upper.toRat, a.2.u, a.2.v⟩

private theorem armWinnerEmit_sum (xs : List (ℕ × Form)) (b : LownerIndexBand)
    (forms : List Form) (x : ℝ) :
    guardedAffineDensity .direct (xs.filterMap (armWinnerEmit b forms)) x =
      (xs.map fun a => ((armWinnerEmit b forms a).map fun t => t.density .direct x).getD 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : armWinnerEmit b forms a <;>
      simp [List.filterMap_cons, h, ← ih, guardedAffineDensity]

private theorem armWinnerEmit_at (b : LownerIndexBand) (forms : List Form) (x : ℝ)
    (a : ℕ × Form)
    (h : (∃ active, lownerWinningBand a.1 a.2 b (armOrderedForms forms) = some active ∧
      armBandAt active x) ↔ armBandAt b x ∧ armWinnerLaw forms x a) :
    ((armWinnerEmit b forms a).map fun t => t.density .direct x).getD 0 =
      if armBandAt b x ∧ armWinnerLaw forms x a then armFormAt a.2 x else 0 := by
  classical
  cases he : lownerWinningBand a.1 a.2 b (armOrderedForms forms) with
  | none =>
    have hn : ¬ (armBandAt b x ∧ armWinnerLaw forms x a) := by
      intro hb
      obtain ⟨active, ha, _⟩ := h.mpr hb
      have : none = some active := by simpa only [he] using ha
      cases this
    simp [armWinnerEmit, he, hn]
  | some active =>
    have h' : armBandAt active x ↔ armBandAt b x ∧ armWinnerLaw forms x a := by
      constructor
      · intro ha
        exact h.mp ⟨active, by simp [he], ha⟩
      · intro hb
        obtain ⟨other, ho, ha⟩ := h.mpr hb
        have hi : some active = some other := by simpa only [he] using ho
        rw [← Option.some.inj hi] at ha
        exact ha
    by_cases hx : armBandAt active x
    · have hlt := Rat.cast_lt.mp (hx.1.trans hx.2)
      have hx' : x ∈ Set.Ioo (active.interval.lower.toRat : ℝ) (active.interval.upper.toRat : ℝ) := hx
      simp [armWinnerEmit, he, h'.mp hx, GuardedAffineInterval.density,
        GuardedCoordinate.physicalWindow, Set.indicator_of_mem hx', hlt, armFormAt]
    · have hnot : ¬ (armBandAt b x ∧ armWinnerLaw forms x a) := fun h => hx (h'.mpr h)
      have hx' : x ∉ Set.Ioo (active.interval.lower.toRat : ℝ) (active.interval.upper.toRat : ℝ) := hx
      simp [armWinnerEmit, he, hnot, GuardedAffineInterval.density,
        GuardedCoordinate.physicalWindow, Set.indicator_of_notMem, hx']

private theorem armWinner_sum_single {α : Type*} (a : α) (g : α → ℝ) (xs : List α)
    (hn : xs.Nodup) (ha : a ∈ xs) (hz : ∀ t ∈ xs, t ≠ a → g t = 0) :
    (xs.map g).sum = g a := by
  induction xs with
  | nil => simp at ha
  | cons t rest ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [List.map_cons, List.sum_cons, List.sum_eq_zero]
      · exact add_zero _
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hz q (List.mem_cons_of_mem _ hq) (fun he => hnot (he ▸ hq))
    · have ht : t ≠ a := fun he => hnot (he.symm ▸ ha)
      rw [List.map_cons, List.sum_cons, hz t List.mem_cons_self ht, zero_add]
      exact ih hrest ha (fun q hq => hz q (List.mem_cons_of_mem _ hq))

private theorem armWinningTerms_ae (b : LownerIndexBand) (hB : b.Valid) (forms : List Form) :
    ∀ᵐ x : ℝ, guardedAffineDensity .direct (lownerWinningTerms b forms) x =
      if armBandAt b x then (armGMax forms).cont x else 0 := by
  classical
  have law (xs : List (ℕ × Form)) : ∀ᵐ x : ℝ, ∀ a ∈ xs,
      ((armWinnerEmit b forms a).map fun t => t.density .direct x).getD 0 =
        if armBandAt b x ∧ armWinnerLaw forms x a then armFormAt a.2 x else 0 := by
    induction xs with
    | nil => exact Eventually.of_forall (by simp)
    | cons a rest ih =>
      filter_upwards [armWinnerBand_ae a.1 a.2 (armOrderedForms forms) b hB, ih] with x hx hr
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact armWinnerEmit_at b forms x t hx
      · exact hr t ht
  filter_upwards [law (armOrderedForms forms)] with x hx
  have he : lownerWinningTerms b forms =
      (armOrderedForms forms).filterMap (armWinnerEmit b forms) := by
    rw [lownerWinningTerms]
    congr 1
  rw [he]
  rw [armWinnerEmit_sum, List.map_congr_left hx]
  by_cases hb : armBandAt b x
  · rw [if_pos hb]
    by_cases hf : forms = []
    · subst forms
      simp [armOrderedForms, armGMax, armGZero, GExpr.cont, GExpr.contAt,
        GuardedDensity.Coeff.eval, GuardedDensity.ICoeff.eval]
    · obtain ⟨a, ha, hlaw, hvalue⟩ := armWinnerLaw_max forms hf x
      have hn : (armOrderedForms forms).Nodup := by
        apply List.Nodup.of_map (f := Prod.fst)
        simpa only [armOrderedForms, List.map_map, Function.comp_def] using
          List.nodup_zipIdx_map_snd forms
      rw [armWinner_sum_single a _ _ hn ha, if_pos ⟨hb, hlaw⟩, hvalue]
      intro t ht hne
      rw [if_neg]
      intro h
      exact hne (armWinnerLaw_unique ht ha h.2 hlaw)
  · simp [hb]

private theorem armGAtom_holds (g : RootAtom) (x : ℝ) :
    (armGAtom g).cont [] x ↔ g.holds x := by
  cases g.strict <;>
    simp [armGAtom, GuardedDensity.Guard.cont, GuardedDensity.Affine.cont,
      GuardedDensity.Coeff.eval, GuardedDensity.ICoeff.eval, RootAtom.holds, add_comm]

private theorem armGAll_at (xs : List GuardedDensity.Guard) (x : ℝ) :
    (armGAll xs).cont [] x ↔ ∀ g ∈ xs, g.cont [] x := by
  induction xs with
  | nil => simp [armGAll, armGTrue, GuardedDensity.Guard.cont, GuardedDensity.IExpr.cont,
      GuardedDensity.ICoeff.eval]
  | cons g xs ih =>
    change g.cont [] x ∧ (armGAll xs).cont [] x ↔ _
    rw [ih, List.forall_mem_cons]

private theorem armGWindow_at (lo hi : ℚ) (x : ℝ) :
    (armGWindow lo hi).cont [] x ↔ (lo : ℝ) < x ∧ x < (hi : ℝ) := by
  unfold armGWindow
  simp only [GuardedDensity.Guard.cont, armGAtom_holds, RootAtom.holds, Rat.cast_one,
    Rat.cast_neg, one_mul, neg_mul, if_true]
  exact and_congr (by constructor <;> intro h <;> linarith only [h])
    (by constructor <;> intro h <;> linarith only [h])

private theorem armGFloorGuard_at (s : LownerCutSource) (k : ℤ) (x : ℝ) :
    (armGFloorGuard s k).cont [] x ↔ (armGSourceFloor s).cont [] x = k := by
  change ((armGSourceFloor s).cont [] x ≤ k ∧ k ≤ (armGSourceFloor s).cont [] x) ↔ _
  exact le_antisymm_iff.symm

private theorem armLiveBand_valid (lo hi : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (i : LownerFormulaIndex)
    (hi' : i ∈ lownerLiveIndices lo hi sources tests) : i.band.Valid :=
  armLiveBand_preserves lo hi sources tests i hi' LownerIndexBand.Valid
    ⟨(guardedClip_bounds lo hi []).1, (guardedClip_bounds lo hi []).2.1⟩
    (fun _ hb _ => LownerIndexBand.valid_restrict hb _)

private theorem armGIndexGuard_ae (a : LownerArmClass) (tests : List RootAtom)
    (i : LownerFormulaIndex) (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts tests) :
    ∀ᵐ x : ℝ, 0 < x → ((armGIndexGuard a i).cont [] x ↔ armBandAt i.band x) := by
  have h (gs : List RootAtom) : ∀ᵐ x : ℝ, ∀ g ∈ gs,
      g.toScaledInt.interior x ↔ g.holds x := by
    induction gs with
    | nil => exact Eventually.of_forall (by simp)
    | cons g gs ih =>
      filter_upwards [GuardedDensity.scaledAtom_interior_ae g, ih] with x hg hs
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hg
      · exact hs t ht
  filter_upwards [h i.band.guards] with x hat hx
  unfold armGIndexGuard
  simp only [GuardedDensity.Guard.cont, armGWindow_at, armGAll_at, List.forall_mem_map,
    armGAtom_holds]
  constructor
  · intro h
    exact (armLiveBand_at _ _ _ _ _ hi x).mpr
      ⟨h.1.1, h.1.2, fun g hg => (hat g hg).mpr (h.2.1 g hg)⟩
  · intro hb
    have hw := (armLiveBand_at _ _ _ _ _ hi x).mp hb
    refine ⟨⟨hw.1, hw.2.1⟩, (fun g hg => (hat g hg).mp (hw.2.2 g hg)), ?_⟩
    intro t ht
    exact (armGFloorGuard_at t.1 t.2 x).mpr (armLiveIndex_floor_at _ _ _ _ _ hi x hx hb t ht)

private theorem armGZero_cont (x : ℝ) : armGZero.cont x = 0 := by
  simpa [armGZero, armGLine, armFormAt] using armGLine_cont ⟨0, 0⟩ x

private theorem armGIndex_ae (a : LownerArmClass) (tests : List RootAtom) (debit : ℚ)
    (i : LownerFormulaIndex) (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts tests)
    (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    ∀ᵐ x : ℝ, 0 < x → (armGIndex a debit i i.groups heads sources).cont x =
      guardedAffineDensity .direct (lownerArmIndexTerms debit i i.groups a.periods heads sources) x := by
  let forms := armGIndexForms debit i i.groups a.periods heads sources
  filter_upwards [armGIndexGuard_ae a tests i hi,
    armWinningTerms_ae i.band (armLiveBand_valid _ _ _ _ _ hi) forms] with x hg hw hx
  rw [← armGIndexForms_emit]
  change (if (armGIndexGuard a i).cont [] x then (armGMax forms).cont x else armGZero.cont x) =
    guardedAffineDensity .direct (lownerWinningTerms i.band forms) x
  rw [hw, armGZero_cont]
  by_cases h : armBandAt i.band x
  · rw [if_pos h, if_pos ((hg hx).mpr h)]
  · rw [if_neg h, if_neg (fun hg' => h ((hg hx).mp hg'))]

private theorem armGLow_at (lo debit : ℚ) (x : ℝ) :
    (armGLow lo debit).cont x = (⟨0, lo, debit, 0⟩ : GuardedAffineInterval).density .direct x := by
  change (if (armGWindow 0 lo).cont [] x then (armGLine ⟨debit, 0⟩).cont x else armGZero.cont x) = _
  rw [armGLine_cont, armGZero_cont]
  by_cases h : (0 : ℝ) < x ∧ x < (lo : ℝ)
  · have hw := (armGWindow_at 0 lo x).mpr (by simpa using h)
    have hlo : (0 : ℚ) < lo := Rat.cast_pos.mp (h.1.trans h.2)
    have hm : x ∈ Set.Ioo (0 : ℝ) (lo : ℝ) := h
    simp [hw, GuardedAffineInterval.density, GuardedCoordinate.physicalWindow,
      Set.indicator_of_mem hm, hlo, armFormAt]
  · have hw : ¬ (armGWindow 0 lo).cont [] x := fun hw =>
      h (by simpa using (armGWindow_at 0 lo x).mp hw)
    have hm : x ∉ Set.Ioo (0 : ℝ) (lo : ℝ) := h
    simp [hw, GuardedAffineInterval.density, GuardedCoordinate.physicalWindow, Set.indicator_of_notMem, hm]

/-- The order-one class expression has exactly the continuum integral of the
public signed affine terms. The equality is local to the positive physical axis. -/
theorem armGExpr_simple_ae (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true) :
    ∀ᵐ x : ℝ, 0 < x → (armGExpr D M u).cont x =
      guardedAffineDensity .direct (armModeClassTerms D M u) x := by
  let a := lownerArmClass D M u
  let inds := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []
  let debit : ℚ := -2 * (1 + a.sigma)
  let heads := a.heads.map LownerArmHead.label
  have hSum (xs : List LownerFormulaIndex) (hSub : ∀ i ∈ xs, i ∈ inds) :
      ∀ᵐ x : ℝ, 0 < x →
        (armGSum (xs.map fun i => armGIndex a debit i i.groups heads a.prefixes)).cont x =
          guardedAffineDensity .direct
            (xs.flatMap fun i => lownerArmIndexTerms debit i i.groups a.periods heads a.prefixes) x := by
    induction xs with
    | nil => exact Eventually.of_forall (fun x _ => armGZero_cont x)
    | cons i xs ih =>
      filter_upwards [armGIndex_ae a [] debit i (hSub i List.mem_cons_self) heads a.prefixes,
        ih (fun t ht => hSub t (List.mem_cons_of_mem _ ht))] with x hi hx hpos
      change (armGIndex a debit i i.groups heads a.prefixes).cont x +
        (armGSum (xs.map fun j => armGIndex a debit j j.groups heads a.prefixes)).cont x = _
      rw [hi hpos, hx hpos]
      simp only [List.flatMap_cons, guardedAffineDensity, List.map_append, List.sum_append]
  filter_upwards [hSum inds (fun _ h => h)] with x hsum hx
  simp only [armGExpr, armModeClassTerms, hSimple, if_true, armGSimple,
    LownerArmClass.simpleTerms, lownerArmIndicesTerms_eq_reference]
  change (armGLow a.lowerEnd debit).cont x +
      (armGSum (inds.map fun i => armGIndex a debit i i.groups heads a.prefixes)).cont x =
    (⟨0, a.lowerEnd, debit, 0⟩ : GuardedAffineInterval).density .direct x +
      guardedAffineDensity .direct
        (inds.flatMap fun i => lownerArmIndexTerms debit i i.groups a.periods heads a.prefixes) x
  rw [armGLow_at, hsum hx]

#print axioms armLiveIndex_floorGuard_mem
#print axioms armLiveIndex_floor_at
#print axioms armGExpr_simple_ae

end CatalanCore.Uniform.Content.Generic.UR
