module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedTerms

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- One labelled fractional source, with phase equal to the fractional part of
    `slope + intercept / x`. -/
structure LownerCutSource where
  label : ℕ
  slope : ℚ
  intercept : ℚ

def lownerBottomForm : Form := ⟨0, 0⟩
def lownerTopForm : Form := ⟨0, 1⟩

def lownerSameForm (a b : Form) : Bool :=
  a.u == b.u && a.v == b.v

def lownerLessForm (a b : Form) (strict : Bool := true) : RootAtom :=
  ⟨b.v - a.v, b.u - a.u, strict⟩

def LownerCutSource.cut (s : LownerCutSource) (k : ℤ) : Form :=
  ⟨s.intercept, s.slope - k⟩

def LownerCutSource.floorGuards (s : LownerCutSource) (k : ℤ) : List RootAtom :=
  let f := s.cut k
  [lownerLessForm lownerBottomForm f false, lownerLessForm f lownerTopForm]

/-- The floor values with positive-width support within the supplied open interval. -/
def LownerCutSource.liveFloors (s : LownerCutSource) (lo hi : ℚ) : List ℤ :=
  if s.intercept = 0 then [⌊s.slope⌋] else
    let a := s.slope + s.intercept / lo
    let b := s.slope + s.intercept / hi
    let first : ℤ := ⌊min a b⌋
    let stop : ℤ := ⌈max a b⌉
    (List.range (stop - first).toNat).map fun k : ℕ => first + (k : ℤ)

structure LownerCutGroup where
  form : Form
  labels : List ℕ

structure LownerCutGroups where
  bottom : LownerCutGroup
  interior : List LownerCutGroup
  top : LownerCutGroup

private def lownerInsertCut (f : Form) (label : ℕ) :
    List LownerCutGroup → List LownerCutGroup
  | [] => [⟨f, [label]⟩]
  | g :: gs =>
    if lownerSameForm f g.form then { g with labels := label :: g.labels } :: gs
    else g :: lownerInsertCut f label gs

/-- Collect identities in the coefficients, folding labels on both boundaries into their groups. -/
@[irreducible]
def lownerGroupCuts (cuts : List (ℕ × Form)) : LownerCutGroups :=
  let groups := cuts.foldl (fun groups (label, f) => lownerInsertCut f label groups) []
  let labels (f : Form) :=
    (groups.find? fun g => lownerSameForm f g.form).map LownerCutGroup.labels |>.getD []
  ⟨⟨lownerBottomForm, labels lownerBottomForm⟩,
    groups.filter fun g =>
      !(lownerSameForm g.form lownerBottomForm || lownerSameForm g.form lownerTopForm),
    ⟨lownerTopForm, labels lownerTopForm⟩⟩

/-- Retain a labelled phase view. Keep both boundary groups even when they have no labels. -/
def LownerCutGroups.view (groups : LownerCutGroups) (keep : ℕ → Bool) : LownerCutGroups :=
  let trim (g : LownerCutGroup) := { g with labels := g.labels.filter keep }
  ⟨trim groups.bottom, groups.interior.filterMap fun g =>
    let g' := trim g
    if g'.labels.isEmpty then none else some g', trim groups.top⟩

/-- The cached interval is the open support of the guards. The retained guard list is in
    reverse insertion order. -/
structure LownerIndexBand where
  interval : RootIntInterval
  guards : List RootAtom

def LownerIndexBand.start (lo hi : ℚ) : LownerIndexBand :=
  ⟨guardedClip lo hi [], []⟩

def LownerIndexBand.restrict (band : LownerIndexBand) (g : RootAtom) : LownerIndexBand :=
  ⟨band.interval.restrict g.toScaledInt, g :: band.guards⟩

def LownerIndexBand.restrict? (band : LownerIndexBand) (g : RootAtom) : Option LownerIndexBand :=
  let next := band.restrict g
  if next.interval.live then some next else none

private def lownerFloorStep (source : LownerCutSource)
    (state : LownerIndexBand × List ℤ) : List (LownerIndexBand × List ℤ) :=
  let (band, floors) := state
  let lo := band.interval.lower.toRat
  let hi := band.interval.upper.toRat
  (source.liveFloors lo hi).map fun k =>
    ((source.floorGuards k).foldl LownerIndexBand.restrict band, k :: floors)

/-- Split only when a comparison has a live child. The insertion prefix is stored reversed. -/
private def lownerInsertOrder (g : LownerCutGroup) (pre : List LownerCutGroup)
    (band : LownerIndexBand) :
    List LownerCutGroup → List (LownerIndexBand × List LownerCutGroup)
  | [] => [(band, pre.reverseAux [g])]
  | h :: hs =>
    let before := band.restrict? (lownerLessForm g.form h.form)
    let after := band.restrict? (lownerLessForm h.form g.form)
    (before.toList.map fun b => (b, pre.reverseAux (g :: h :: hs))) ++
      (after.toList.flatMap fun b => lownerInsertOrder g (h :: pre) b hs)

def lownerOrderStep (g : LownerCutGroup)
    (state : LownerIndexBand × List LownerCutGroup) :
    List (LownerIndexBand × List LownerCutGroup) :=
  lownerInsertOrder g [] state.1 state.2

/-- Readable reference: enumerate all insertion positions, then retain live supports. -/
def lownerInsertOrderReference (g : LownerCutGroup) (pre : List LownerCutGroup)
    (band : LownerIndexBand) :
    List LownerCutGroup → List (LownerIndexBand × List LownerCutGroup)
  | [] => [(band, pre.reverseAux [g])]
  | h :: hs =>
    (band.restrict (lownerLessForm g.form h.form), pre.reverseAux (g :: h :: hs)) ::
      lownerInsertOrderReference g (h :: pre)
        (band.restrict (lownerLessForm h.form g.form)) hs

def LownerIndexBand.Valid (band : LownerIndexBand) : Prop :=
  0 < band.interval.lower.den ∧ 0 < band.interval.upper.den

theorem LownerIndexBand.valid_restrict {band : LownerIndexBand} (h : band.Valid) (g : RootAtom) :
    (band.restrict g).Valid :=
  let h' := band.interval.restrict_bounds g.toScaledInt h.1 h.2
  ⟨h'.1, h'.2.1⟩

theorem LownerIndexBand.live_of_restrict {band : LownerIndexBand} (h : band.Valid)
    (g : RootAtom) (live : (band.restrict g).interval.live = true) :
    band.interval.live = true :=
  ((band.interval.restrict_bounds g.toScaledInt h.1 h.2).2.2 live).1

private theorem lownerInsertOrderReference_dead (g : LownerCutGroup)
    (pre groups : List LownerCutGroup) (band : LownerIndexBand) (h : band.Valid)
    (dead : band.interval.live ≠ true) :
    (lownerInsertOrderReference g pre band groups).filter (fun e => e.1.interval.live) = [] := by
  induction groups generalizing pre band with
  | nil => simp [lownerInsertOrderReference, dead]
  | cons x xs ih =>
    have db : (band.restrict (lownerLessForm g.form x.form)).interval.live ≠ true :=
      fun hv => dead (band.live_of_restrict h _ hv)
    have da : (band.restrict (lownerLessForm x.form g.form)).interval.live ≠ true :=
      fun hv => dead (band.live_of_restrict h _ hv)
    simp [lownerInsertOrderReference, db,
      ih (x :: pre) _ (band.valid_restrict h _) da]

private theorem lownerInsertOrder_eq_reference (g : LownerCutGroup)
    (pre groups : List LownerCutGroup) (band : LownerIndexBand) (h : band.Valid)
    (live : band.interval.live = true) :
    lownerInsertOrder g pre band groups =
      (lownerInsertOrderReference g pre band groups).filter (fun e => e.1.interval.live) := by
  induction groups generalizing pre band with
  | nil => simp [lownerInsertOrder, lownerInsertOrderReference, live]
  | cons x xs ih =>
    let l := band.restrict (lownerLessForm g.form x.form)
    let r := band.restrict (lownerLessForm x.form g.form)
    have hr : r.Valid := band.valid_restrict h _
    by_cases hb : l.interval.live = true <;> by_cases ha : r.interval.live = true
    · simp [lownerInsertOrder, LownerIndexBand.restrict?, lownerInsertOrderReference,
        l, r, hb, ha,
        ih (x :: pre) r hr ha]
    · simp [lownerInsertOrder, LownerIndexBand.restrict?, lownerInsertOrderReference,
        l, r, hb, ha,
        lownerInsertOrderReference_dead g (x :: pre) xs r hr ha]
    · simp [lownerInsertOrder, LownerIndexBand.restrict?, lownerInsertOrderReference,
        l, r, hb, ha,
        ih (x :: pre) r hr ha]
    · simp [lownerInsertOrder, LownerIndexBand.restrict?, lownerInsertOrderReference,
        l, r, hb, ha,
        lownerInsertOrderReference_dead g (x :: pre) xs r hr ha]

/-- Direct insertion and exhaustive positions have exactly the same live outputs. -/
theorem lownerOrderStep_eq_reference (g : LownerCutGroup)
    (state : LownerIndexBand × List LownerCutGroup) (h : state.1.Valid)
    (live : state.1.interval.live = true) :
    lownerOrderStep g state =
      (lownerInsertOrderReference g [] state.1 state.2).filter (fun e => e.1.interval.live) :=
  lownerInsertOrder_eq_reference g [] state.2 state.1 h live

#print axioms lownerOrderStep_eq_reference

def lownerOppositeGuard (g : RootAtom) : RootAtom :=
  ⟨-g.slope, -g.intercept, !g.strict⟩

private def lownerMaskStep (g : RootAtom) (state : LownerIndexBand × List Bool) :
    List (LownerIndexBand × List Bool) :=
  ((state.1.restrict? g).toList.map fun b => (b, true :: state.2)) ++
    ((state.1.restrict? (lownerOppositeGuard g)).toList.map fun b => (b, false :: state.2))

structure LownerFormulaIndex where
  band : LownerIndexBand
  floors : List ℤ
  reached : List Bool
  groups : LownerCutGroups

/-- Live floor tuples, reached masks and strict orders, built in that order.
    Sources are in the same order as the resulting floor list. -/
@[irreducible]
def lownerLiveIndices (lo hi : ℚ) (sources : List LownerCutSource)
    (reachedTests : List RootAtom) : List LownerFormulaIndex :=
  if 0 < lo ∧ lo < hi then
    let initial := LownerIndexBand.start lo hi
    let floorStates := sources.foldl (fun states s => states.flatMap (lownerFloorStep s))
      [(initial, [])]
    floorStates.flatMap fun (band, floorsRev) =>
      let floors := floorsRev.reverse
      let groups := lownerGroupCuts ((sources.zip floors).map fun (s, k) => (s.label, s.cut k))
      let masks := reachedTests.foldl (fun states g => states.flatMap (lownerMaskStep g))
        [(band, [])]
      masks.flatMap fun (maskBand, reachedRev) =>
        let orders := groups.interior.foldl (fun states g => states.flatMap (lownerOrderStep g))
          [(maskBand, [])]
        orders.map fun (orderBand, interior) =>
          ⟨orderBand, floors, reachedRev.reverse, { groups with interior := interior }⟩
  else []

structure LownerFormulaWindow where
  ordinal : ℕ
  lower : LownerCutGroup
  upper : LownerCutGroup
  below : List ℕ

/-- The scaled residue width divided by two. -/
def LownerFormulaWindow.weight (window : LownerFormulaWindow) : Form :=
  let l := window.lower.form
  let u := window.upper.form
  ⟨(u.u - l.u) / 2, (u.v - l.v) / 2⟩

def LownerFormulaWindow.cutBelow (window : LownerFormulaWindow) (label : ℕ) : Bool :=
  window.below.contains label

private def lownerAdjacentWindows (ordinal : ℕ) (lower : LownerCutGroup)
    (below : List ℕ) : List LownerCutGroup → List LownerFormulaWindow
  | [] => []
  | upper :: rest =>
    let below' := lower.labels ++ below
    ⟨ordinal, lower, upper, below'⟩ ::
      lownerAdjacentWindows (ordinal + 1) upper below' rest

@[irreducible]
def LownerCutGroups.windows (groups : LownerCutGroups) : List LownerFormulaWindow :=
  lownerAdjacentWindows 0 groups.bottom [] (groups.interior ++ [groups.top])

end CatalanCore.Uniform.Content.Generic.UR
