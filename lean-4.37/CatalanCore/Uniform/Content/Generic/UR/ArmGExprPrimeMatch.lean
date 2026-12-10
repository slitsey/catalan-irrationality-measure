module

public import CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
public import CatalanCore.Uniform.Content.Generic.UR.ArmClassCutIndex
public import CatalanCore.Uniform.Content.Generic.UR.ArmModeIntegral
import all CatalanCore.Uniform.Content.Generic.UR.ArmWinnerSemantics
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset MeasureTheory HOL
open scoped Classical

private def armMatchSite (g : RootAtom) : ℚ := -g.intercept / g.slope

private def armIndexFormMatchAtoms (i : LownerFormulaIndex) (fs : List Form) : List RootAtom :=
  let ordered := armOrderedForms fs
  i.band.guards ++ ordered.flatMap fun f => ordered.map fun g =>
    lownerLessForm g.2 f.2 (g.1 < f.1)

private def armIndexMatchAtoms (a : LownerArmClass) (i : LownerFormulaIndex) : List RootAtom :=
  armIndexFormMatchAtoms i
    (armGIndexForms (-2 * (1 + a.sigma)) i i.groups a.periods
      (a.heads.map LownerArmHead.label) a.prefixes)

/-- Exact rational sites sufficient for pointwise use of the signed
order-one class formula. This set is fixed before choosing a prime. -/
def armSimpleFormulaTieSites (a : LownerArmClass) : Finset ℚ :=
  (a.lowerEnd :: a.upperEnd ::
    ((lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []).flatMap
      fun i => (armIndexMatchAtoms a i).map armMatchSite)).toFinset

private theorem armScaled_at_site (g : RootAtom) (x : ℝ) (hx : x ≠ (armMatchSite g : ℝ)) :
    g.toScaledInt.interior x ↔ g.holds x :=
  (GuardedDensity.scaledAtom_interior g x).trans
    (GuardedDensity.atomInterior_holds g x (Or.inr hx))

private theorem armGIndexGuard_live_at (a : LownerArmClass) (tests : List RootAtom)
    (i : LownerFormulaIndex) (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts tests)
    (x : ℝ) (hx : 0 < x)
    (hSites : ∀ g ∈ i.band.guards, x ≠ (armMatchSite g : ℝ)) :
    (armGIndexGuard a i).cont [] x ↔ armBandAt i.band x := by
  unfold armGIndexGuard
  simp only [GuardedDensity.Guard.cont, armGWindow_at, armGAll_at, List.forall_mem_map, armGAtom_holds]
  constructor
  · intro h
    exact (armLiveBand_at _ _ _ _ _ hi x).mpr
      ⟨h.1.1, h.1.2, fun g hg => (armScaled_at_site g x (hSites g hg)).mpr (h.2.1 g hg)⟩
  · intro hb
    have hw := (armLiveBand_at _ _ _ _ _ hi x).mp hb
    refine ⟨⟨hw.1, hw.2.1⟩, (fun g hg => armScaledInterior_holds g x (hw.2.2 g hg)), ?_⟩
    intro t ht
    exact (armGFloorGuard_at t.1 t.2 x).mpr (armLiveIndex_floor_at _ _ _ _ _ hi x hx hb t ht)

private theorem armGIndexGuard_at (a : LownerArmClass)
    (i : LownerFormulaIndex) (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts [])
    (x : ℝ) (hx : 0 < x) (hSites : ∀ g ∈ i.band.guards, x ≠ (armMatchSite g : ℝ)) :
    (armGIndexGuard a i).cont [] x ↔ armBandAt i.band x :=
  armGIndexGuard_live_at a [] i hi x hx hSites

/-- Away from the rational comparison sites, the emitted winner density
equals the pointwise maximum on the active index band. -/
theorem armWinner_at_sites (b : LownerIndexBand) (hB : b.Valid) (forms : List Form)
    (x : ℝ) (hSites :
      let ordered := forms.zipIdx.map fun (f, i) => (i, f)
      ∀ f ∈ ordered, ∀ g ∈ ordered,
        x ≠ (armMatchSite (lownerLessForm g.2 f.2 (g.1 < f.1)) : ℝ)) :
    guardedAffineDensity .direct (lownerWinningTerms b forms) x =
      if (b.interval.lower.toRat : ℝ) < x ∧ x < (b.interval.upper.toRat : ℝ)
      then (armGMax forms).cont x else 0 := by
  classical
  have law (a : ℕ × Form) (ha : a ∈ armOrderedForms forms) :
      ((armWinnerEmit b forms a).map fun t => t.density .direct x).getD 0 =
        if armBandAt b x ∧ armWinnerLaw forms x a then armFormAt a.2 x else 0 := by
    apply armWinnerEmit_at b forms x a
    rw [armWinnerBand_at a.1 a.2 x (armOrderedForms forms) b hB]
    have hab (g : ℕ × Form) (hg : g ∈ armOrderedForms forms) :
        (lownerLessForm g.2 a.2 (g.1 < a.1)).toScaledInt.interior x ↔
          if g.1 < a.1 then armFormAt g.2 x < armFormAt a.2 x else armFormAt g.2 x ≤ armFormAt a.2 x :=
      (armScaled_at_site _ x (hSites a ha g hg)).trans
        (by simpa using armLessForm_holds g.2 a.2 (decide (g.1 < a.1)) x)
    exact and_congr Iff.rfl ⟨fun h g hg hne => (hab g hg).mp (h g hg hne),
      fun h g hg hne => (hab g hg).mpr (h g hg hne)⟩
  have he : lownerWinningTerms b forms = (armOrderedForms forms).filterMap (armWinnerEmit b forms) := by
    rw [lownerWinningTerms]
    congr 1
  rw [he, armWinnerEmit_sum, List.map_congr_left law]
  by_cases hb : armBandAt b x
  · have hb' : (b.interval.lower.toRat : ℝ) < x ∧ x < (b.interval.upper.toRat : ℝ) := hb
    rw [if_pos hb']
    by_cases hf : forms = []
    · subst forms
      simp [armOrderedForms, armGMax, armGZero_cont]
    · obtain ⟨a, ha, hlaw, hvalue⟩ := armWinnerLaw_max forms hf x
      have hn : (armOrderedForms forms).Nodup := by
        apply List.Nodup.of_map (f := Prod.fst)
        simpa only [armOrderedForms, List.map_map, Function.comp_def] using List.nodup_zipIdx_map_snd forms
      rw [armWinner_sum_single a _ _ hn ha, if_pos ⟨hb, hlaw⟩, hvalue]
      intro t ht hne
      rw [if_neg]
      exact fun h => hne (armWinnerLaw_unique ht ha h.2 hlaw)
  · have hb' : ¬ ((b.interval.lower.toRat : ℝ) < x ∧ x < (b.interval.upper.toRat : ℝ)) := hb
    simp [hb, hb']

private theorem armGIndex_projected_matches_sites (a : LownerArmClass) (tests : List RootAtom)
    (i : LownerFormulaIndex) (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts tests)
    (view : LownerCutGroups) (debit : ℚ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (x : ℝ) (hx : 0 < x)
    (hSites : ∀ g ∈ armIndexFormMatchAtoms i
      (armGIndexForms debit {i with groups := view} view a.periods heads sources),
      x ≠ (armMatchSite g : ℝ)) :
    (armGIndex a debit {i with groups := view} view heads sources).cont x =
      guardedAffineDensity .direct (lownerArmIndexTerms debit {i with groups := view}
        view a.periods heads sources) x := by
  let forms := armGIndexForms debit {i with groups := view} view a.periods heads sources
  have hb := armGIndexGuard_live_at a tests i hi x hx (fun g hg => hSites g (List.mem_append_left _ hg))
  have hw := armWinner_at_sites i.band (armLiveBand_valid _ _ _ _ _ hi) forms x (by
    dsimp only
    intro f hf g hg
    apply hSites
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
  rw [← armGIndexForms_emit]
  change (if (armGIndexGuard a i).cont [] x then (armGMax forms).cont x else armGZero.cont x) =
    guardedAffineDensity .direct (lownerWinningTerms i.band forms) x
  rw [hw, armGZero_cont]
  by_cases h : (i.band.interval.lower.toRat : ℝ) < x ∧ x < (i.band.interval.upper.toRat : ℝ)
  · rw [if_pos h, if_pos (hb.mpr h)]
  · rw [if_neg h, if_neg (fun hi => h (hb.mp hi))]

private theorem armGIndex_matches_sites (a : LownerArmClass)
    (i : LownerFormulaIndex) (hi : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts [])
    (x : ℝ) (hx : 0 < x) (hSites : ∀ g ∈ armIndexMatchAtoms a i, x ≠ (armMatchSite g : ℝ)) :
    (armGIndex a (-2 * (1 + a.sigma)) i i.groups (a.heads.map LownerArmHead.label) a.prefixes).cont x =
      guardedAffineDensity .direct (lownerArmIndexTerms (-2 * (1 + a.sigma)) i i.groups
        a.periods (a.heads.map LownerArmHead.label) a.prefixes) x := by
  cases i
  exact armGIndex_projected_matches_sites a [] _ hi _ _ _ _ x hx hSites

/-- The exact order-one expression equals the signed emitted density at
every positive point outside the fixed rational guard and winner sites. -/
theorem armGExpr_simple_matches_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hSimple : D.collectedTerms.all (fun t => t.2.1 == 1) = true)
    (x : ℝ) (hx : 0 < x)
    (hSites : ∀ q ∈ armSimpleFormulaTieSites (lownerArmClass D M u), x ≠ (q : ℝ)) :
    (armGExpr D M u).cont x = guardedAffineDensity .direct (armModeClassTerms D M u) x := by
  let a := lownerArmClass D M u
  let inds := lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []
  let debit : ℚ := -2 * (1 + a.sigma)
  let heads := a.heads.map LownerArmHead.label
  have hSum (xs : List LownerFormulaIndex) (hSub : ∀ i ∈ xs, i ∈ inds) :
      (armGSum (xs.map fun i => armGIndex a debit i i.groups heads a.prefixes)).cont x =
        guardedAffineDensity .direct
          (xs.flatMap fun i => lownerArmIndexTerms debit i i.groups a.periods heads a.prefixes) x := by
    induction xs with
    | nil => exact armGZero_cont x
    | cons i xs ih =>
      have hi := hSub i List.mem_cons_self
      have hSite (g : RootAtom) (hg : g ∈ armIndexMatchAtoms a i) : x ≠ (armMatchSite g : ℝ) := by
        apply hSites
        apply List.mem_toFinset.mpr
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨g, hg, rfl⟩⟩))
      have hm := armGIndex_matches_sites a i hi x hx hSite
      change (armGIndex a debit i i.groups heads a.prefixes).cont x +
        (armGSum (xs.map fun j => armGIndex a debit j j.groups heads a.prefixes)).cont x = _
      rw [hm, ih (fun t ht => hSub t (List.mem_cons_of_mem _ ht))]
      simp only [List.flatMap_cons, guardedAffineDensity, List.map_append, List.sum_append,
        debit, heads]
  simp only [armGExpr, armModeClassTerms, hSimple, if_true, armGSimple,
    LownerArmClass.simpleTerms, lownerArmIndicesTerms_eq_reference]
  change (armGLow a.lowerEnd debit).cont x +
      (armGSum (inds.map fun i => armGIndex a debit i i.groups heads a.prefixes)).cont x =
    (⟨0, a.lowerEnd, debit, 0⟩ : GuardedAffineInterval).density .direct x +
      guardedAffineDensity .direct
        (inds.flatMap fun i => lownerArmIndexTerms debit i i.groups a.periods heads a.prefixes) x
  rw [armGLow_at, hSum inds (fun _ h => h)]

private abbrev armHigherHeads (a : LownerArmClass) : List LownerPoleHead :=
  a.heads.map fun h => ⟨h.label, h.phase, h.move⟩

private abbrev armHigherTests (a : LownerArmClass) : List RootAtom :=
  (armHigherHeads a).map fun head => head.reachTest a.upper

private abbrev armHigherDebit (a : LownerArmClass) (depth : ℕ) : ℚ :=
  -((depth : ℚ) + 1) * (1 + a.sigma)

private abbrev armHigherGroups (a : LownerArmClass) :=
  lownerReachGroups (lownerLiveIndices a.lowerEnd a.upperEnd a.cuts (armHigherTests a))

private def armHigherGroupAtoms (a : LownerArmClass)
    (group : List Bool × List LownerFormulaIndex) : List RootAtom :=
  let reached := lownerReachedLabels (armHigherHeads a) group.1
  let depth := lownerReachedDepth a.terms reached
  if depth = 0 then [] else
    let sources := lownerDepthPrefixes a.prefixes reached depth
    group.2.flatMap fun i =>
      let view := lownerReachedCutView i.groups [0, 1] reached
      armIndexFormMatchAtoms i
        (armGIndexForms (armHigherDebit a depth) {i with groups := view} view
          a.periods reached sources)

/-- The fixed endpoints, reach walls, and winner comparison sites of the
higher-order expression. -/
def armHigherFormulaTieSites (a : LownerArmClass) : Finset ℚ :=
  (a.lowerEnd :: a.upperEnd ::
    ((armHigherTests a ++ (armHigherGroups a).flatMap (armHigherGroupAtoms a)).map
      armMatchSite)).toFinset

private theorem armGHigher_group_matches_sites (a : LownerArmClass)
    (group : List Bool × List LownerFormulaIndex) (hg : group ∈ armHigherGroups a)
    (x : ℝ) (hx : 0 < x)
    (hSites : ∀ q ∈ armHigherFormulaTieSites a, x ≠ (q : ℝ)) :
    let reached := lownerReachedLabels (armHigherHeads a) group.1
    let depth := lownerReachedDepth a.terms reached
    let sources := lownerDepthPrefixes a.prefixes reached depth
    let terms (i : LownerFormulaIndex) :=
      let view := lownerReachedCutView i.groups [0, 1] reached
      lownerArmIndexTerms (armHigherDebit a depth) {i with groups := view} view
        a.periods reached sources
    let expr (i : LownerFormulaIndex) :=
      let view := lownerReachedCutView i.groups [0, 1] reached
      armGIndex a (armHigherDebit a depth) {i with groups := view} view reached sources
    (if depth = 0 then armGZero else armGSum (group.2.map expr)).cont x =
      guardedAffineDensity .direct (if depth = 0 then [] else group.2.flatMap terms) x := by
  dsimp only
  let reached := lownerReachedLabels (armHigherHeads a) group.1
  let depth := lownerReachedDepth a.terms reached
  let sources := lownerDepthPrefixes a.prefixes reached depth
  let view (i : LownerFormulaIndex) := lownerReachedCutView i.groups [0, 1] reached
  let expr (i : LownerFormulaIndex) :=
    armGIndex a (armHigherDebit a depth) {i with groups := view i} (view i) reached sources
  let terms (i : LownerFormulaIndex) :=
    lownerArmIndexTerms (armHigherDebit a depth) {i with groups := view i} (view i)
      a.periods reached sources
  change (if depth = 0 then armGZero else armGSum (group.2.map expr)).cont x =
    guardedAffineDensity .direct (if depth = 0 then [] else group.2.flatMap terms) x
  by_cases hd : depth = 0
  · simpa only [if_pos hd, guardedAffineDensity, List.map_nil, List.sum_nil] using armGZero_cont x
  rw [if_neg hd, if_neg hd]
  have hEach (i : LownerFormulaIndex) (hi : i ∈ group.2) :
      (expr i).cont x = guardedAffineDensity .direct (terms i) x := by
    apply armGIndex_projected_matches_sites a (armHigherTests a) i
      (lownerReachGroups_mem _ _ _ hg hi) (view i) (armHigherDebit a depth) reached sources x hx
    intro g hAtom
    apply hSites
    apply List.mem_toFinset.mpr
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨g, List.mem_append_right _ (List.mem_flatMap.mpr ⟨group, hg, ?_⟩), rfl⟩
    unfold armHigherGroupAtoms
    rw [if_neg hd]
    exact List.mem_flatMap.mpr ⟨i, hi, hAtom⟩
  suffices ∀ xs : List LownerFormulaIndex, (∀ i ∈ xs, i ∈ group.2) →
      (armGSum (xs.map expr)).cont x = guardedAffineDensity .direct (xs.flatMap terms) x by
    exact this group.2 (fun _ h => h)
  intro xs
  induction xs with
  | nil =>
    intro _
    exact armGZero_cont x
  | cons i xs ih =>
    intro hSub
    change (expr i).cont x + (armGSum (xs.map expr)).cont x =
      guardedAffineDensity .direct ((terms i) ++ xs.flatMap terms) x
    rw [hEach i (hSub i List.mem_cons_self), ih (fun j hj => hSub j (List.mem_cons_of_mem _ hj))]
    simp only [guardedAffineDensity, List.map_append, List.sum_append]

/-- At every positive prime coordinate away from the fixed rational sites,
the higher-order expression is exactly the emitted signed class density. -/
theorem armGExpr_higher_matches_sites (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ)
    (hHigher : D.collectedTerms.all (fun t => t.2.1 == 1) = false)
    (x : ℝ) (hx : 0 < x)
    (hSites : ∀ q ∈ armHigherFormulaTieSites (lownerArmClass D M u), x ≠ (q : ℝ)) :
    (armGExpr D M u).cont x = guardedAffineDensity .direct (armModeClassTerms D M u) x := by
  let a := lownerArmClass D M u
  let low := min a.lowerEnd a.upperEnd
  let debit := armHigherDebit a (lownerTermDepth a.terms)
  let E (group : List Bool × List LownerFormulaIndex) : GExpr :=
    let reached := lownerReachedLabels (armHigherHeads a) group.1
    let depth := lownerReachedDepth a.terms reached
    if depth = 0 then armGZero else
      let sources := lownerDepthPrefixes a.prefixes reached depth
      armGSum (group.2.map fun i =>
        let view := lownerReachedCutView i.groups [0, 1] reached
        armGIndex a (armHigherDebit a depth) {i with groups := view} view reached sources)
  let T (group : List Bool × List LownerFormulaIndex) : List GuardedAffineInterval :=
    let reached := lownerReachedLabels (armHigherHeads a) group.1
    let depth := lownerReachedDepth a.terms reached
    if depth = 0 then [] else
      let sources := lownerDepthPrefixes a.prefixes reached depth
      group.2.flatMap fun i =>
        let view := lownerReachedCutView i.groups [0, 1] reached
        lownerArmIndexTerms (armHigherDebit a depth) {i with groups := view} view
          a.periods reached sources
  have hSum (xs : List (List Bool × List LownerFormulaIndex))
      (hSub : ∀ g ∈ xs, g ∈ armHigherGroups a) :
      (armGSum (xs.map E)).cont x = guardedAffineDensity .direct (xs.flatMap T) x := by
    induction xs with
    | nil => exact armGZero_cont x
    | cons group xs ih =>
      change (E group).cont x + (armGSum (xs.map E)).cont x =
        guardedAffineDensity .direct (T group ++ xs.flatMap T) x
      have hOne : (E group).cont x = guardedAffineDensity .direct (T group) x :=
        armGHigher_group_matches_sites a group (hSub group List.mem_cons_self) x hx hSites
      rw [hOne, ih (fun g hg => hSub g (List.mem_cons_of_mem _ hg))]
      simp only [guardedAffineDensity, List.map_append, List.sum_append]
  simp only [armGExpr, armModeClassTerms, hHigher, Bool.false_eq_true, if_false,
    LownerArmClass.higherTerms_eq_reference]
  change (armGLow low debit).cont x + (armGSum ((armHigherGroups a).map E)).cont x =
    (⟨0, low, debit, 0⟩ : GuardedAffineInterval).density .direct x +
      guardedAffineDensity .direct ((armHigherGroups a).flatMap T) x
  rw [armGLow_at, hSum _ (fun _ h => h)]

#print axioms armGExpr_higher_matches_sites

#print axioms armWinner_at_sites
#print axioms armGExpr_simple_matches_sites

end CatalanCore.Uniform.Content.Generic.UR
