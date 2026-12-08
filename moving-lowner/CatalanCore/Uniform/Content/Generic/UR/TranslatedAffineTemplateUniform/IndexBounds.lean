module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
public import CatalanCore.Uniform.Content.Generic.UR.ArmLiveIndexUnique
public import CatalanCore.Uniform.Content.Generic.UR.ArmClassCutIndex
public import CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
public import Mathlib.Order.Interval.Set.Infinite
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport
import all CatalanCore.Uniform.Content.Generic.UR.ArmClassWeightedRead
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL

private theorem au_live_within (lo hi : ℚ) (sources : List LownerCutSource)
    (tests : List RootAtom) (i : LownerFormulaIndex)
    (hm : i∈lownerLiveIndices lo hi sources tests) : LownerBandWithin lo hi i.band := by
  unfold lownerLiveIndices at hm
  split at hm
  · rename_i h
    simp only [List.mem_flatMap,List.mem_map] at hm
    obtain ⟨⟨floorBand,floors⟩,hf,⟨maskBand,flags⟩,hMask,⟨orderBand,order⟩,hOrd,rfl⟩ := hm
    have hf' := foldStateInvariant lownerFloorStep
      (fun s => LownerBandWithin lo hi s.1) (floorStepWithin h.1)
      sources [(LownerIndexBand.start lo hi,[])]
      (by simp [start_within h.2]) (floorBand,floors) hf
    have hm' := foldStateInvariant lownerMaskStep
      (fun s => LownerBandWithin lo hi s.1) maskStepWithin
      tests [(floorBand,[])] (by simp [hf']) (maskBand,flags) hMask
    exact foldStateInvariant lownerOrderStep
      (fun s => LownerBandWithin lo hi s.1)
      (fun g s t hv hmem => insertOrderWithin g [] s.2 s.1 t hv hmem)
      _ [(maskBand,[])] (by simp [hm']) (orderBand,order) hOrd
  · simp at hm

private theorem au_live_cut_read (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hM : M.Covers D.shifts) (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerArmClass D M u).lowerEnd
      (lownerArmClass D M u).upperEnd (lownerArmClass D M u).cuts []) :
    ∃ x : ℚ, 0<x ∧ ArmClassCutRead (lownerArmClass D M u) x i := by
  classical
  let a := lownerArmClass D M u
  have hb := au_live_within a.lowerEnd a.upperEnd a.cuts [] i hi
  have hw : i.band.interval.lower.toRat < i.band.interval.upper.toRat :=
    (RootFraction.toRat_lt _ _ hb.valid.1 hb.valid.2).mp hb.live
  obtain ⟨x,hx,hAway⟩ := (Set.Ioo_infinite hw).exists_notMem_finset (armClassCutTieSites a)
  have hl : a.lowerEnd<x := hb.lower.trans_lt hx.1
  have hu : x<a.upperEnd := hx.2.trans_le hb.upper
  have hp : 0<x := (armModeClass_domain D M u hM).1.trans hl
  obtain ⟨j,hj⟩ := armClassCutRead_at D M u x hM hl hu hAway
  have hActive := armLiveSimpleIndex_active a.lowerEnd a.upperEnd x a.cuts hp i hi hx
  have hm : j∈(lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []).filter
      (fun q => decide (q.band.Contains x)) := List.mem_filter.mpr ⟨hj.live,decide_eq_true hj.atPoint⟩
  rw [hActive] at hm
  have he : j=i := List.mem_singleton.mp hm
  subst j
  exact ⟨x,hp,hj⟩

private theorem au_live_bounds (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (hM : M.Covers D.shifts) (i : LownerFormulaIndex)
    (hi : i∈lownerLiveIndices (lownerArmClass D M u).lowerEnd
      (lownerArmClass D M u).upperEnd (lownerArmClass D M u).cuts [])
    (w : LownerFormulaWindow) (hw : w∈i.groups.windows) :
    (armCountedWindowBounds i w).lower≤(armCountedWindowBounds i w).upper := by
  obtain ⟨x,hx,hr⟩ := au_live_cut_read D M u hM i hi
  let a := lownerArmClass D M u
  let view := i.groups
  have hOrdered := hr.ordered
  let s₀ : LownerCutSource := ⟨0, 0, 1⟩
  let s₁ : LownerCutSource := ⟨1, 0, a.upper⟩
  have hm₀ : s₀ ∈ a.cuts := by simp [s₀, LownerArmClass.cuts]
  have hm₁ : s₁ ∈ a.cuts := by simp [s₁, LownerArmClass.cuts]
  let q₀ := (1 : ℚ) / x
  let q₁ := a.upper / x
  have f₀ : i.floors[0]?.getD 0 = ⌊q₀⌋ := by
    have h := armClass_cutFloor D M u s₀ hm₀ x
    rw [← hr.floors] at h
    change i.floors[0]? = some ⌊(0 : ℚ) + 1 / x⌋ at h
    simpa only [Option.getD_some, zero_add] using congrArg (·.getD (0 : ℤ)) h
  have f₁ : i.floors[1]?.getD 0 = ⌊q₁⌋ := by
    have h := armClass_cutFloor D M u s₁ hm₁ x
    rw [← hr.floors] at h
    change i.floors[1]? = some ⌊(0 : ℚ) + a.upper / x⌋ at h
    simpa only [zero_add, Option.getD_some] using congrArg (·.getD (0 : ℤ)) h
  have hA : a.upper = 1 + 2 * armModeRankSuffix M := by
    change (lownerArmClass D M u).upper = _
    rw [LownerArmClass.upper, lownerArmClass]
    rfl
  have hq : q₀ ≤ q₁ :=
    div_le_div_of_nonneg_right (by rw [hA]; linarith [armModeRankSuffix_pos M hM]) hx.le
  have hFloor := Int.floor_mono hq
  simp only [armCountedWindowBounds, lownerWindowLabelBounds, lownerWindowLabelBound, f₀, f₁]
  apply Int.toNat_le_toNat
  obtain hlt | he := hFloor.lt_or_eq
  · cases w.cutBelow 0 <;> cases w.cutBelow 1 <;> simp_all <;> omega
  · obtain ⟨y, hyL, hyU⟩ := exists_between (armCutWindow_endpoints view x w hOrdered hw).2.2
    have hBelow (s : LownerCutSource) (hm : s ∈ a.cuts) :
        w.cutBelow s.label = true ↔ (s.cut ⌊s.slope + s.intercept / x⌋).eval x < y := by
      rw [armCutWindow_cutBelow view x y w hOrdered hw hyL hyU s.label]
      have hLabel (f : Form) := hr.labels s hm f
      constructor
      · rintro ⟨g, hg, hs, hv⟩
        have hg' := (hLabel g.form).mp ⟨g, hg, rfl, hs⟩
        simpa only [hg'] using hv
      · intro hv
        obtain ⟨g, hg, hg', hs⟩ := (hLabel _).mpr rfl
        exact ⟨g, hg, hs, by rwa [hg']⟩
    have hv₀ : (s₀.cut ⌊q₀⌋).eval x = (q₀ - (⌊q₀⌋ : ℤ)) * x := by
      simpa only [s₀, q₀, zero_add] using armCut_eval_fraction s₀ x hx
    have hv₁ : (s₁.cut ⌊q₁⌋).eval x = (q₁ - (⌊q₁⌋ : ℤ)) * x := by
      simpa only [s₁, q₁, zero_add] using armCut_eval_fraction s₁ x hx
    have hVal : (s₀.cut ⌊q₀⌋).eval x ≤ (s₁.cut ⌊q₁⌋).eval x := by
      rw [hv₀, hv₁, he]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hq _) hx.le
    have hb₀ : w.cutBelow 0 = true ↔ (s₀.cut ⌊q₀⌋).eval x < y := by
      simpa only [s₀, q₀, zero_add] using hBelow s₀ hm₀
    have hb₁ : w.cutBelow 1 = true ↔ (s₁.cut ⌊q₁⌋).eval x < y := by
      simpa only [s₁, q₁, zero_add] using hBelow s₁ hm₁
    have himp : w.cutBelow 1 = true → w.cutBelow 0 = true :=
      fun h => hb₀.mpr (hVal.trans_lt (hb₁.mp h))
    rw [he]
    cases h₀ : w.cutBelow 0 <;> cases h₁ : w.cutBelow 1 <;> simp_all <;> omega

#print axioms au_live_bounds
end CatalanCore.Uniform.Content.Generic.UR
