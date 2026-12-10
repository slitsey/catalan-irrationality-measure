module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaFloorSound
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityClip

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Set

private structure LownerBandWithin (lo hi : ℚ) (band : LownerIndexBand) : Prop where
  valid : band.Valid
  live : band.interval.live = true
  lower : lo ≤ band.interval.lower.toRat
  upper : band.interval.upper.toRat ≤ hi

private theorem start_within {lo hi : ℚ} (h : lo < hi) :
    LownerBandWithin lo hi (LownerIndexBand.start lo hi) := by
  have hB := guardedClip_bounds lo hi []
  have hV : (LownerIndexBand.start lo hi).Valid := ⟨hB.1, hB.2.1⟩
  have hlo : (LownerIndexBand.start lo hi).interval.lower.toRat = lo := Rat.num_divInt_den lo
  have hhi : (LownerIndexBand.start lo hi).interval.upper.toRat = hi := Rat.num_divInt_den hi
  refine ⟨hV, (RootFraction.toRat_lt _ _ hV.1 hV.2).mpr ?_, hlo.symm.le, hhi.le⟩
  rwa [hlo, hhi]

private theorem restrictWithin {lo hi : ℚ} {band : LownerIndexBand}
    (h : LownerBandWithin lo hi band) (g : RootAtom)
    (hl : (band.restrict g).interval.live = true) :
    LownerBandWithin lo hi (band.restrict g) := by
  have hd := band.interval.restrict_bounds g.toScaledInt h.valid.1 h.valid.2
  have hb := hd.2.2 hl
  exact ⟨band.valid_restrict h.valid g, hl, h.lower.trans hb.2.1, hb.2.2.trans h.upper⟩

private theorem restrictToListWithin {lo hi : ℚ} {band : LownerIndexBand}
    (h : LownerBandWithin lo hi band) (g : RootAtom) (out : LownerIndexBand)
    (hm : out ∈ (band.restrict? g).toList) : LownerBandWithin lo hi out := by
  by_cases hl : (band.restrict g).interval.live = true
  · have he : out = band.restrict g := by simpa [LownerIndexBand.restrict?, hl] using hm
    subst out
    exact restrictWithin h g hl
  · simp [LownerIndexBand.restrict?, hl] at hm

private theorem restrictList_interval (guards : List RootAtom) (band : LownerIndexBand) :
    (guards.foldl LownerIndexBand.restrict band).interval =
      guards.foldl (fun a g => a.restrict g.toScaledInt) band.interval := by
  induction guards generalizing band with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, LownerIndexBand.restrict]

private theorem restrictList_bounds (guards : List RootAtom) (band : LownerIndexBand)
    (h : band.Valid) :
    let out := guards.foldl LownerIndexBand.restrict band
    out.Valid ∧ (out.interval.live = true →
      band.interval.live = true ∧ band.interval.lower.toRat ≤ out.interval.lower.toRat ∧
        out.interval.upper.toRat ≤ band.interval.upper.toRat) := by
  induction guards generalizing band with
  | nil =>
    exact ⟨h, fun h => ⟨h, le_rfl, le_rfl⟩⟩
  | cons g gs ih =>
    change _ ∧ _
    have hNext := band.valid_restrict h g
    have hr := ih (band.restrict g) hNext
    refine ⟨hr.1, fun hv => ?_⟩
    have hRest := hr.2 hv
    have hb := (band.interval.restrict_bounds g.toScaledInt h.1 h.2).2.2 hRest.1
    exact ⟨hb.1, hb.2.1.trans hRest.2.1, hRest.2.2.trans hb.2.2⟩

private theorem floorStepWithin {lo hi : ℚ} (hlo : 0 < lo) (s : LownerCutSource)
    (state out : LownerIndexBand × List ℤ) (h : LownerBandWithin lo hi state.1)
    (hm : out ∈ lownerFloorStep s state) : LownerBandWithin lo hi out.1 := by
  rcases state with ⟨band, floors⟩
  unfold lownerFloorStep at hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  let a := band.interval.lower.toRat
  let b := band.interval.upper.toRat
  have ha : 0 < a := hlo.trans_le h.lower
  have hab : a < b := (RootFraction.toRat_lt _ _ h.valid.1 h.valid.2).mp h.live
  obtain ⟨x, hx, hx', hg⟩ := s.liveFloors_interior ha hab hk
  let out := (s.floorGuards k).foldl LownerIndexBand.restrict band
  have hClip := GuardedDensity.clipFold_mem (s.floorGuards k) band.interval
    h.valid.1 h.valid.2 (x : ℝ)
  dsimp only at hClip
  have hPos :
      (x : ℝ) ∈ Ioo (out.interval.lower.toRat : ℝ) (out.interval.upper.toRat : ℝ) := by
    dsimp only [out]
    rw [restrictList_interval]
    exact hClip.mpr ⟨⟨Rat.cast_lt.mpr hx, Rat.cast_lt.mpr hx'⟩, hg⟩
  have hb := restrictList_bounds (s.floorGuards k) band h.valid
  dsimp only at hb
  have hl : out.interval.live = true :=
    (RootFraction.toRat_lt _ _ hb.1.1 hb.1.2).mpr (Rat.cast_lt.mp (hPos.1.trans hPos.2))
  have hn := hb.2 hl
  exact ⟨hb.1, hl, h.lower.trans hn.2.1, hn.2.2.trans h.upper⟩

private theorem maskStepWithin {lo hi : ℚ} (g : RootAtom)
    (state out : LownerIndexBand × List Bool) (h : LownerBandWithin lo hi state.1)
    (hm : out ∈ lownerMaskStep g state) : LownerBandWithin lo hi out.1 := by
  simp only [lownerMaskStep, List.mem_append, List.mem_map] at hm
  rcases hm with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · exact restrictToListWithin h g b hb
  · exact restrictToListWithin h (lownerOppositeGuard g) b hb

private theorem insertOrderWithin {lo hi : ℚ} (g : LownerCutGroup)
    (pre groups : List LownerCutGroup) (band : LownerIndexBand)
    (out : LownerIndexBand × List LownerCutGroup) (h : LownerBandWithin lo hi band)
    (hm : out ∈ lownerInsertOrder g pre band groups) : LownerBandWithin lo hi out.1 := by
  induction groups generalizing pre band with
  | nil =>
    have he : out = (band, pre.reverseAux [g]) := by simpa [lownerInsertOrder] using hm
    subst out
    exact h
  | cons a xs ih =>
    simp only [lownerInsertOrder, List.mem_append, List.mem_map, List.mem_flatMap] at hm
    rcases hm with ⟨b, hb, rfl⟩ | ⟨b, hb, he⟩
    · exact restrictToListWithin h (lownerLessForm g.form a.form) b hb
    · exact ih (a :: pre) b (restrictToListWithin h (lownerLessForm a.form g.form) b hb) he

private theorem foldStateInvariant {ι α : Type} (step : ι → α → List α) (P : α → Prop)
    (hStep : ∀ i s t, P s → t ∈ step i s → P t)
    (inputs : List ι) (initial : List α) (hStart : ∀ s ∈ initial, P s) :
    ∀ t ∈ inputs.foldl (fun states i => states.flatMap (step i)) initial, P t := by
  induction inputs generalizing initial with
  | nil => exact hStart
  | cons i rest ih =>
    apply ih
    intro s hs
    obtain ⟨a, ha, hs⟩ := List.mem_flatMap.mp hs
    exact hStep i a s (hStart a ha) hs

/-- Every index from the public live enumeration has valid endpoints and positive width. -/
theorem lownerLiveIndices_band_bounds (lo hi : ℚ) (sources : List LownerCutSource)
    (reachedTests : List RootAtom) (index : LownerFormulaIndex)
    (hm : index ∈ lownerLiveIndices lo hi sources reachedTests) :
    index.band.Valid ∧ lo ≤ index.band.interval.lower.toRat ∧
      index.band.interval.lower.toRat ≤ index.band.interval.upper.toRat ∧
      index.band.interval.upper.toRat ≤ hi := by
  unfold lownerLiveIndices at hm
  split at hm
  · rename_i h
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨⟨floorBand, floors⟩, hf, ⟨maskBand, flags⟩, hMask, ⟨orderBand, order⟩, hOrd, rfl⟩ := hm
    have hf' := foldStateInvariant lownerFloorStep
      (fun s => LownerBandWithin lo hi s.1) (floorStepWithin h.1)
      sources [(LownerIndexBand.start lo hi, [])]
      (by simp [start_within h.2]) (floorBand, floors) hf
    have hm' := foldStateInvariant lownerMaskStep
      (fun s => LownerBandWithin lo hi s.1) maskStepWithin
      reachedTests [(floorBand, [])] (by simp [hf']) (maskBand, flags) hMask
    have ho := foldStateInvariant lownerOrderStep
      (fun s => LownerBandWithin lo hi s.1)
      (fun g s t hv hmem => insertOrderWithin g [] s.2 s.1 t hv hmem)
      _ [(maskBand, [])] (by simp [hm']) (orderBand, order) hOrd
    have hPos := (RootFraction.toRat_lt _ _ ho.valid.1 ho.valid.2).mp ho.live
    exact ⟨ho.valid, ho.lower, hPos.le, ho.upper⟩
  · simp at hm

#print axioms lownerLiveIndices_band_bounds

end CatalanCore.Uniform.Content.Generic.UR
