module

public import CatalanCore.Uniform.Content.Generic.UR.ArmLiveIndexRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
public import Mathlib.Data.List.Nodup
import all CatalanCore.Uniform.Content.Generic.UR.ArmLiveIndexRead
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open scoped Classical

private theorem armFilter_flat_map {α β : Type*} (xs : List α) (f : α → List β)
    (p : α → Bool) (q : β → Bool)
    (h : ∀ a ∈ xs, ∀ t ∈ f a, q t = true → p a = true) :
    (xs.flatMap f).filter q = (xs.filter p).flatMap (fun a => (f a).filter q) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hx := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.flatMap_cons, List.filter_append, hx, List.filter_cons]
    cases hp : p a with
    | true => simp [hp]
    | false =>
      have hf : (f a).filter q = [] := List.filter_eq_nil_iff.mpr (fun t ht hq => by
        have he := h a List.mem_cons_self t ht hq
        rw [hp] at he
        exact Bool.noConfusion he)
      simp [hp, hf]

private theorem armFilter_flat_map_one {α β : Type*} (xs : List α) (f : α → List β)
    (p : α → Bool) (q : β → Bool)
    (h : ∀ a ∈ xs, ∀ t ∈ f a, q t = true → p a = true)
    (hWidth : ∀ a ∈ xs, ((f a).filter q).length ≤ 1)
    (hx : (xs.filter p).length ≤ 1) :
    ((xs.flatMap f).filter q).length ≤ 1 := by
  rw [armFilter_flat_map xs f p q h]
  cases he : xs.filter p with
  | nil => simp
  | cons a rest =>
    have hz : rest.length = 0 := by
      have hh := hx
      simp only [he, List.length_cons] at hh
      omega
    have ha : a ∈ xs := List.mem_of_mem_filter (he.symm ▸ List.mem_cons_self)
    rw [List.eq_nil_of_length_eq_zero hz]
    simpa using hWidth a ha

private theorem armFold_active_one {ι α : Type*} (todo : List ι) (step : ι → α → List α)
    (ok : α → Prop) (p : α → Bool)
    (hStep : ∀ e a, ok a → ∀ b ∈ step e a, ok b ∧ (p b = true → p a = true))
    (hWidth : ∀ e a, ok a → ((step e a).filter p).length ≤ 1)
    (xs : List α) (hOk : ∀ a ∈ xs, ok a) (hx : (xs.filter p).length ≤ 1) :
    ((todo.foldl (fun ys e => ys.flatMap (step e)) xs).filter p).length ≤ 1 := by
  induction todo generalizing xs with
  | nil => exact hx
  | cons e todo ih =>
    apply ih (xs.flatMap (step e))
    · intro b hb
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hb
      exact (hStep e a (hOk a ha) b h).1
    · exact armFilter_flat_map_one xs (step e) p p
        (fun a ha b hb => (hStep e a (hOk a ha) b hb).2)
        (fun a ha => hWidth e a (hOk a ha)) hx

private theorem armFold_active_back {ι α : Type*} (todo : List ι) (step : ι → α → List α)
    (ok : α → Prop) (p : α → Bool)
    (hStep : ∀ e a, ok a → ∀ b ∈ step e a, ok b ∧ (p b = true → p a = true))
    (xs : List α) (hOk : ∀ a ∈ xs, ok a)
    (b : α) (hb : b ∈ todo.foldl (fun ys e => ys.flatMap (step e)) xs) (hP : p b = true) :
    ∃ a ∈ xs, p a = true := by
  induction todo generalizing xs with
  | nil => exact ⟨b, hb, hP⟩
  | cons e todo ih =>
    have hOk' : ∀ a ∈ xs.flatMap (step e), ok a := by
      intro a ha
      obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp ha
      exact (hStep e c (hOk c hc) a h).1
    obtain ⟨a, ha, hp⟩ := ih _ hOk' hb
    obtain ⟨c, hc, ha'⟩ := List.mem_flatMap.mp ha
    exact ⟨c, hc, (hStep e c (hOk c hc) a ha').2 hp⟩

private theorem armNodup_active_one {α : Type*} (xs : List α) (hN : xs.Nodup)
    (a : α) (hEq : ∀ b ∈ xs, b = a) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons b xs =>
    have hRest : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun d hd => by
      have hb := hEq b List.mem_cons_self
      have hD := hEq d (List.mem_cons_of_mem _ hd)
      have hm : b ∈ xs := by simpa only [hb, hD] using hd
      exact (List.nodup_cons.mp hN).1 hm)
    simp [hRest]

private theorem armFloor_liveNodup (s : LownerCutSource) (lo hi : ℚ) :
    (s.liveFloors lo hi).Nodup := by
  unfold LownerCutSource.liveFloors
  split
  · simp
  · apply List.Nodup.map _ List.nodup_range
    intro j k he
    change _ + (j : ℤ) = _ + (k : ℤ) at he
    exact Int.ofNat_injective (add_left_cancel he)

private theorem armFloor_active_step (x : ℚ) (s : LownerCutSource)
    (a b : LownerIndexBand × List ℤ) (hV : a.1.Valid)
    (hm : b ∈ lownerFloorStep s a) :
    b.1.Valid ∧ (b.1.Contains x → a.1.Contains x) := by
  rcases a with ⟨band, floors⟩
  unfold lownerFloorStep at hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  exact ⟨(restrictList_bounds (s.floorGuards k) band hV).1,
    fun hx => ((armBand_clip_at band hV x (s.floorGuards k)).mp hx).1⟩

private theorem armFloor_active_one (x : ℚ) (hx : 0 < x) (s : LownerCutSource)
    (a : LownerIndexBand × List ℤ) (hV : a.1.Valid) :
    ((lownerFloorStep s a).filter (fun e => decide (e.1.Contains x))).length ≤ 1 := by
  rcases a with ⟨band, floors⟩
  let ks := s.liveFloors band.interval.lower.toRat band.interval.upper.toRat
  let f (k : ℤ) := ((s.floorGuards k).foldl LownerIndexBand.restrict band, k :: floors)
  change ((ks.map f).filter (fun a => decide (a.1.Contains x))).length ≤ 1
  rw [List.filter_map, List.length_map]
  apply armNodup_active_one _ (List.Nodup.filter _ (armFloor_liveNodup _ _ _))
    ⌊s.slope + s.intercept / x⌋
  intro k hk
  have hAt : (f k).1.Contains x := of_decide_eq_true (List.mem_filter.mp hk).2
  have hg := ((armBand_clip_at band hV x (s.floorGuards k)).mp hAt).2
  have hQ := armSourceFloor_of_guards s k (x : ℝ) (Rat.cast_pos.mpr hx) hg
  rw [armGSourceFloor_cont, ← div_eq_mul_inv, ← Rat.cast_div, ← Rat.cast_add, Rat.floor_cast] at hQ
  exact hQ.symm

private theorem armRestrictOption_at (b out : LownerIndexBand) (hV : b.Valid)
    (g : RootAtom) (x : ℚ) (hm : out ∈ (b.restrict? g).toList) :
    out.Valid ∧ (out.Contains x → b.Contains x ∧ g.toScaledInt.interior (x : ℝ)) := by
  by_cases hl : (b.restrict g).interval.live = true
  · have he : out = b.restrict g := by simpa [LownerIndexBand.restrict?, hl] using hm
    subst out
    refine ⟨b.valid_restrict hV g, fun hx => ?_⟩
    have hh := (armBand_clip_at b hV x [g]).mp hx
    exact ⟨hh.1, hh.2 g List.mem_cons_self⟩
  · simp [LownerIndexBand.restrict?, hl] at hm

private theorem armInsert_active_step (x : ℚ) (g : LownerCutGroup)
    (pre xs : List LownerCutGroup) (b : LownerIndexBand) (hV : b.Valid)
    (out : LownerIndexBand × List LownerCutGroup) (hm : out ∈ lownerInsertOrder g pre b xs) :
    out.1.Valid ∧ (out.1.Contains x → b.Contains x) := by
  induction xs generalizing pre b with
  | nil =>
    have he : out = (b, pre.reverseAux [g]) := by simpa [lownerInsertOrder] using hm
    subst out
    exact ⟨hV, id⟩
  | cons a xs ih =>
    simp only [lownerInsertOrder, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with ⟨m, hm, rfl⟩ | ⟨m, hm, hRec⟩
    · have h := armRestrictOption_at b m hV _ x hm
      exact ⟨h.1, fun hx => (h.2 hx).1⟩
    · have h := armRestrictOption_at b m hV _ x hm
      have h' := ih (a :: pre) m h.1 hRec
      exact ⟨h'.1, fun hx => (h.2 (h'.2 hx)).1⟩

private theorem armInsert_active_one (x : ℚ) (g : LownerCutGroup)
    (pre xs : List LownerCutGroup) (b : LownerIndexBand) (hV : b.Valid) :
    ((lownerInsertOrder g pre b xs).filter (fun e => decide (e.1.Contains x))).length ≤ 1 := by
  induction xs generalizing pre b with
  | nil =>
    simp only [lownerInsertOrder, List.filter_cons, List.filter_nil]
    split <;> simp
  | cons a xs ih =>
    let l := (b.restrict? (lownerLessForm g.form a.form)).toList.map
      (fun c => (c, pre.reverseAux (g :: a :: xs)))
    let r := (b.restrict? (lownerLessForm a.form g.form)).toList.flatMap
      (fun c => lownerInsertOrder g (a :: pre) c xs)
    let active : LownerIndexBand × List LownerCutGroup → Bool := fun e => decide (e.1.Contains x)
    change ((l ++ r).filter active).length ≤ 1
    rw [List.filter_append, List.length_append]
    have hL : (l.filter active).length ≤ 1 := by
      dsimp only [l]
      cases he : b.restrict? (lownerLessForm g.form a.form) <;>
        simp [he, List.filter_cons] <;> split <;> simp
    have hR : (r.filter active).length ≤ 1 := by
      dsimp only [r]
      cases he : b.restrict? (lownerLessForm a.form g.form) with
      | none => simp [he]
      | some c =>
        have hc := (armRestrictOption_at b c hV (lownerLessForm a.form g.form) x (by simp [he])).1
        simpa [he, active] using ih (a :: pre) c hc
    by_cases h : armFormAt g.form (x : ℝ) < armFormAt a.form (x : ℝ)
    · have hr : r.filter active = [] := List.filter_eq_nil_iff.mpr (fun out hOut hP => by
        obtain ⟨c, hc, hout⟩ := List.mem_flatMap.mp hOut
        have hC := armRestrictOption_at b c hV (lownerLessForm a.form g.form) x hc
        have hi' := (armInsert_active_step x g (a :: pre) xs c hC.1 out hout).2
          (of_decide_eq_true hP)
        have hI := armScaledInterior_holds _ _ (hC.2 hi').2
        have he : armFormAt a.form (x : ℝ) < armFormAt g.form (x : ℝ) := by
          simpa using (armLessForm_holds a.form g.form true (x : ℝ)).mp hI
        exact h.not_ge he.le)
      simpa only [hr, List.length_nil, add_zero] using hL
    · have hl : l.filter active = [] := List.filter_eq_nil_iff.mpr (fun out hOut hP => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hOut
        have hC := armRestrictOption_at b c hV (lownerLessForm g.form a.form) x hc
        have hI := armScaledInterior_holds _ _ (hC.2 (of_decide_eq_true hP)).2
        exact h (by simpa using (armLessForm_holds g.form a.form true (x : ℝ)).mp hI))
      simpa only [hl, List.length_nil, zero_add] using hR

/-- In the simple enumeration at most one live floor-and-order branch
contains a positive point. In particular the actual live index is unique
in the list, including multiplicity. -/
theorem armLiveSimpleIndex_active (lo hi x : ℚ) (sources : List LownerCutSource)
    (hx : 0 < x) (i : LownerFormulaIndex) (hIndex : i ∈ lownerLiveIndices lo hi sources [])
    (hAt : i.band.Contains x) :
    (lownerLiveIndices lo hi sources []).filter (fun q => decide (q.band.Contains x)) = [i] := by
  have hWidth :
      ((lownerLiveIndices lo hi sources []).filter (fun q => decide (q.band.Contains x))).length ≤ 1 := by
    rw [lownerLiveIndices]
    split
    · let start := LownerIndexBand.start lo hi
      let floors := sources.foldl (fun ys s => ys.flatMap (lownerFloorStep s)) [(start, [])]
      let fp : LownerIndexBand × List ℤ → Bool := fun s => decide (s.1.Contains x)
      let op : LownerIndexBand × List LownerCutGroup → Bool := fun s => decide (s.1.Contains x)
      let next (s : LownerIndexBand × List ℤ) : List LownerFormulaIndex :=
        let fs := s.2.reverse
        let groups := lownerGroupCuts ((sources.zip fs).map fun (g, k) => (g.label, g.cut k))
        (groups.interior.foldl (fun ys g => ys.flatMap (lownerOrderStep g)) [(s.1, [])]).map
          (fun (band, order) => ⟨band, fs, [], { groups with interior := order }⟩)
      simp only [List.foldl_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_nil]
      change ((floors.flatMap next).filter _).length ≤ 1
      have hs : start.Valid := ⟨(guardedClip_bounds lo hi []).1, (guardedClip_bounds lo hi []).2.1⟩
      have hFV : ∀ a ∈ floors, a.1.Valid := foldStateInvariant lownerFloorStep
        (fun s => s.1.Valid) (fun s a b ha hb => (armFloor_active_step x s a b ha hb).1)
        _ _ (by simp [hs])
      have hFStep (s : LownerCutSource) (a : LownerIndexBand × List ℤ) (ha : a.1.Valid)
          (b : LownerIndexBand × List ℤ) (hb : b ∈ lownerFloorStep s a) :
          b.1.Valid ∧ (fp b = true → fp a = true) := by
        have h := armFloor_active_step x s a b ha hb
        exact ⟨h.1, fun ht => decide_eq_true (h.2 (of_decide_eq_true ht))⟩
      have hFOne := armFold_active_one sources lownerFloorStep (fun s => s.1.Valid) fp hFStep
        (fun s a ha => armFloor_active_one x hx s a ha)
        [(start, [])] (by simp [hs]) (by simp [List.filter_cons] <;> split <;> simp)
      have hOStep (g : LownerCutGroup) (a : LownerIndexBand × List LownerCutGroup) (ha : a.1.Valid)
          (b : LownerIndexBand × List LownerCutGroup) (hb : b ∈ lownerOrderStep g a) :
          b.1.Valid ∧ (op b = true → op a = true) := by
        have h := armInsert_active_step x g [] a.2 a.1 ha b hb
        exact ⟨h.1, fun ht => decide_eq_true (h.2 (of_decide_eq_true ht))⟩
      apply armFilter_flat_map_one floors next fp _ ?_ ?_ hFOne
      · intro s hs' q hq hActive
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
        obtain ⟨c, hc, hP⟩ := armFold_active_back _ lownerOrderStep
          (fun s => s.1.Valid) op hOStep _ (by simp [hFV s hs']) b hb hActive
        have hEq : c = (s.1, []) := by simpa using hc
        subst c
        exact hP
      · intro s hs'
        dsimp only [next]
        rw [List.filter_map, List.length_map]
        exact armFold_active_one _ lownerOrderStep (fun s => s.1.Valid) op hOStep
          (fun g a ha => armInsert_active_one x g [] a.2 a.1 ha)
          _ (by simp [hFV s hs']) (by simp [List.filter_cons] <;> split <;> simp)
    · simp
  have hMem : i ∈ (lownerLiveIndices lo hi sources []).filter (fun q => decide (q.band.Contains x)) :=
    List.mem_filter.mpr ⟨hIndex, decide_eq_true hAt⟩
  cases he : (lownerLiveIndices lo hi sources []).filter (fun q => decide (q.band.Contains x)) with
  | nil => simp [he] at hMem
  | cons j tail =>
    have hz : tail = [] := List.eq_nil_of_length_eq_zero (by
      simp only [he, List.length_cons] at hWidth
      omega)
    rw [hz]
    have hh : i = j := by simpa only [he, hz, List.mem_singleton] using hMem
    rw [hh]

#print axioms armLiveSimpleIndex_active

end CatalanCore.Uniform.Content.Generic.UR
