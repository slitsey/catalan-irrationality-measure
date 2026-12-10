module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
import CatalanCore.Linalg.PackedMatrix

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The two moment coordinates on a basis of one side, and the early all-zero count. -/
structure LownerArmSide where
  moments : List (ℚ × ℚ)
  early : ℕ

def LownerArmSide.held (s : LownerArmSide) (z : ℚ) : ℕ :=
  s.moments.length - if s.moments.any (fun (a, b) => b != z * a) then 1 else 0

/-- A side with zero mass on its whole kernel contributes no isolated level. -/
def LownerArmSide.level (s : LownerArmSide) : Option ℚ := do
  let (a, b) ← s.moments.find? fun (a, _) => a != 0
  let z := b / a
  if s.moments.all (fun (m, v) => v == z * m) then some z else none

/-- Held dimension on the mass line ℓ_∞ = ⟨1, 0⟩: the mass vanishes on the held space. -/
def LownerArmSide.heldInf (s : LownerArmSide) : ℕ :=
  s.moments.length - if s.moments.any (fun (a, _) => a != 0) then 1 else 0

/-- The side's zero-load point is ∞: no mass on its whole kernel, and some moment. -/
def LownerArmSide.levelInf (s : LownerArmSide) : Bool :=
  s.moments.all (fun (a, _) => a == 0) && s.moments.any (fun (_, b) => b != 0)

structure LownerArmWindowCount where
  weight : Form
  columns : LownerArmSide
  rows : LownerArmSide
  /-- At reached order one the block is exact modulo p², so both held sides count. -/
  paired : Bool

def LownerArmWindowCount.restricted (c : LownerArmWindowCount) (z : ℚ) : ℕ :=
  let bC := c.columns.held z
  let bR := c.rows.held z
  let early := if z = 0 then c.columns.early + c.rows.early else 0
  if c.paired then bC + bR else bC + bR - min (min bC bR) (bC + bR - early)

/-- Restricted count at ∞. The early masks live at level 0 only, so without the p² fact this is
max(bC, bR). -/
def LownerArmWindowCount.restrictedInf (c : LownerArmWindowCount) : ℕ :=
  if c.paired then c.columns.heldInf + c.rows.heldInf else max c.columns.heldInf c.rows.heldInf

private def lownerArmEarlyCount (digits : ℕ → LownerDigit) (early : ℕ → Bool)
    (rows cols : List ℕ) : ℕ :=
  (cols.filter fun j => early j && rows.all (fun i => lownerBlockEntry digits i j == 0)).length

/-- The complete local input at fixed mode, unit, period cap and ordered term support.
    Window width affects the score after the block read. -/
structure LownerArmReadKey where
  lower : ℕ
  upper : ℕ
  offsets : List ℤ
  earlyStop : ℕ
  deriving DecidableEq

private def lownerWindowKey (index : LownerFormulaIndex) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (w : LownerFormulaWindow) :
    LownerArmReadKey :=
  let floorOf (l : ℕ) := index.floors[l]?.getD 0
  let offset (l : ℕ) : ℤ := (if w.cutBelow l then 1 else 0) - floorOf l
  let bounds := lownerWindowLabelBounds w 0 1 (floorOf 0) (floorOf 1)
  ⟨bounds.lower, bounds.upper, sources.map (fun t => offset t.1.label),
    heads.foldl (fun stop l => min stop ((1 : ℤ) - offset l).toNat) bounds.upper⟩

private def lownerReadWindowKey (n : ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) (key : LownerArmReadKey) :
    LownerArmSide × LownerArmSide :=
  let bounds : LownerLabelBounds := ⟨key.lower, key.upper⟩
  let sourceCounts := sources.zip key.offsets
  let ds := ((List.range key.upper).map (fun j =>
    sourceCounts.foldl (fun acc (src, δ) =>
      let count := min n ((j : ℤ) + δ).toNat
      acc.add (src.2[count]?.getD LownerDigit.zero)) LownerDigit.zero)).toArray
  let digits (j : ℕ) := ds[j]?.getD LownerDigit.zero
  let early (j : ℕ) := decide (j < key.earlyStop)
  let rows := bounds.labels 0
  let cols := bounds.labels 1
  let load (i : ℕ) : ℚ × ℚ := (1, (digits i).value)
  let frame : LownerJointFrame ℚ := ⟨cols.map load,
    rows.map (fun i => ⟨load i, cols.map (lownerBlockEntry digits i)⟩)⟩
  match lownerJointMoments frame with
  | (cm, rm) =>
    (⟨cm, lownerArmEarlyCount digits early rows cols⟩,
     ⟨rm, lownerArmEarlyCount digits early cols rows⟩)

/-- The digit sources are the reached terms of maximal order, so one term of order one means
that the reached order is one. -/
def lownerArmPaired (sources : List (LownerHurwitzTerm × Array LownerDigit)) : Bool :=
  sources.any fun s => s.1.order == 1

private def lownerApplyWindowRead (paired : Bool) (w : LownerFormulaWindow)
    (read : LownerArmSide × LownerArmSide) : LownerArmWindowCount :=
  ⟨w.weight, read.1, read.2, paired⟩

private def lownerArmWeighted (debit : ℚ) (counts : List LownerArmWindowCount)
    (count : LownerArmWindowCount → ℕ) : Form :=
  counts.foldl (fun total c =>
    let m : ℚ := count c
    ⟨total.u + m * c.weight.u, total.v + m * c.weight.v⟩) ⟨debit, 0⟩

/-- The C13 lines across both parities. Transposing swaps the two sides of each
    window; first counts both nullities and restricted is symmetric. -/
@[irreducible]
def lownerArmCandidateForms (debit : ℚ) (counts : List LownerArmWindowCount) : List Form :=
  let first := lownerArmWeighted debit counts
    (fun c => c.columns.moments.length + c.rows.moments.length)
  let levels := (0 :: counts.flatMap (fun c =>
    c.columns.level.toList ++ c.rows.level.toList)).eraseDups
  let infinity := if counts.any (fun c => c.columns.levelInf || c.rows.levelInf) then
    [lownerArmWeighted debit counts (fun c => 2 * c.restrictedInf)] else []
  let forms := first :: (levels.map (fun z => lownerArmWeighted debit counts
    (fun c => 2 * c.restricted z)) ++ infinity)
  (forms.foldl (fun fs f => if fs.any (lownerSameForm f) then fs else f :: fs) []).reverse

private def lownerWinningBand (i : ℕ) (line : Form) (band : LownerIndexBand) :
    List (ℕ × Form) → Option LownerIndexBand
  | [] => some band
  | (j, other) :: rest =>
    if j = i then lownerWinningBand i line band rest else do
      let next ← band.restrict? (lownerLessForm other line (j < i))
      lownerWinningBand i line next rest

/-- Emit the live §10 maximum terms from an index, with a deterministic tie order. -/
@[irreducible]
def lownerWinningTerms (band : LownerIndexBand) (forms : List Form) :
    List GuardedAffineInterval :=
  let ordered := forms.zipIdx.map (fun (f, i) => (i, f))
  ordered.filterMap fun (i, f) => do
    let active ← lownerWinningBand i f band ordered
    pure ⟨active.interval.lower.toRat, active.interval.upper.toRat, f.u, f.v⟩


private theorem lownerWinningBand_bounds (i : ℕ) (form : Form)
    (band : LownerIndexBand) (ordered : List (ℕ × Form)) (active : LownerIndexBand)
    (hValid : band.Valid) (h : lownerWinningBand i form band ordered = some active) :
    band.interval.lower.toRat ≤ active.interval.lower.toRat ∧
      active.interval.upper.toRat ≤ band.interval.upper.toRat := by
  induction ordered generalizing band with
  | nil =>
    have he : band = active := Option.some.inj h
    subst active
    exact ⟨le_rfl, le_rfl⟩
  | cons head rest ih =>
    obtain ⟨j, other⟩ := head
    by_cases he : j = i
    · apply ih band hValid
      simpa [lownerWinningBand, he] using h
    · let g := lownerLessForm other form (j < i)
      let next := band.restrict g
      by_cases hLive : next.interval.live = true
      · have hL : (band.restrict (lownerLessForm other form (j < i))).interval.live = true := hLive
        have hNext : lownerWinningBand i form next rest = some active := by
          simpa [lownerWinningBand, he, LownerIndexBand.restrict?, hL] using h
        have hN := ih next (band.valid_restrict hValid g) hNext
        have hb :=
          (band.interval.restrict_bounds g.toScaledInt hValid.1 hValid.2).2.2 hLive
        exact ⟨hb.2.1.trans hN.1, hN.2.trans hb.2.2⟩
      · have hL : (band.restrict (lownerLessForm other form (j < i))).interval.live ≠ true := hLive
        simp [lownerWinningBand, he, LownerIndexBand.restrict?, hL] at h

/-- The compiler keeps every emitted term inside its supplied index band. -/
theorem lownerWinningTerms_bounds (band : LownerIndexBand) (forms : List Form)
    (hValid : band.Valid) (t : GuardedAffineInterval) (ht : t ∈ lownerWinningTerms band forms) :
    band.interval.lower.toRat ≤ t.lower ∧ t.upper ≤ band.interval.upper.toRat := by
  unfold lownerWinningTerms at ht
  obtain ⟨⟨i, f⟩, _, he⟩ := List.mem_filterMap.mp ht
  let ordered := forms.zipIdx.map fun (v, j) => (j, v)
  cases hs : lownerWinningBand i f band ordered with
  | none => simp [ordered, hs] at he
  | some active =>
    have hT : (⟨active.interval.lower.toRat, active.interval.upper.toRat, f.u, f.v⟩ :
        GuardedAffineInterval) = t := by
      simpa [ordered, hs] using he
    subst t
    exact lownerWinningBand_bounds i f band ordered active hValid hs

#print axioms lownerWinningTerms_bounds

/-- Simple and higher translated arms share the C13 counts. The early-mask heads
    can be larger than the digit support at the current maximal reached order. -/
@[irreducible]
def lownerArmIndexTerms (debit : ℚ) (index : LownerFormulaIndex)
    (view : LownerCutGroups) (periods : ℕ) (heads : List ℕ)
    (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    List GuardedAffineInterval :=
  let counts := view.windows.map fun w =>
    lownerApplyWindowRead (lownerArmPaired sources) w (lownerReadWindowKey periods sources (lownerWindowKey index heads sources w))
  lownerWinningTerms index.band (lownerArmCandidateForms debit counts)



private def lownerForceRat {β : Type} (v : ℚ) (k : ℚ → β) : β :=
  let forceNat := @CatalanCore.Linalg.PackedMatrix.forceNat
  match v.num with
  | .ofNat n => forceNat n fun n' => forceNat v.den fun d => k (Rat.divInt (.ofNat n') d)
  | .negSucc n => forceNat n fun n' => forceNat v.den fun d => k (Rat.divInt (.negSucc n') d)

private theorem lownerForceRat_eq {β : Type} (v : ℚ) (k : ℚ → β) :
    lownerForceRat v k = k v := by
  have eq := Rat.num_divInt_den v
  unfold lownerForceRat
  cases h : v.num <;>
    simp only [CatalanCore.Linalg.PackedMatrix.forceNat_eq, ← h, eq]

private def lownerForceMoments {β : Type} :
    List (ℚ × ℚ) → (List (ℚ × ℚ) → β) → β
  | [], k => k []
  | (a, b) :: ms, k =>
    lownerForceRat a fun a' => lownerForceRat b fun b' =>
      lownerForceMoments ms fun ms' => k ((a', b') :: ms')

private theorem lownerForceMoments_eq {β : Type} (ms : List (ℚ × ℚ))
    (k : List (ℚ × ℚ) → β) : lownerForceMoments ms k = k ms := by
  induction ms generalizing k with
  | nil => rfl
  | cons p ms ih =>
    rcases p with ⟨a, b⟩
    simp only [lownerForceMoments, lownerForceRat_eq, ih]

private def lownerForceRead {β : Type} (r : LownerArmSide × LownerArmSide)
    (k : LownerArmSide × LownerArmSide → β) : β :=
  match r with
  | (a, b) =>
    lownerForceMoments a.moments fun am =>
      lownerForceMoments b.moments fun bm =>
        CatalanCore.Linalg.PackedMatrix.forceNat a.early fun ae =>
          CatalanCore.Linalg.PackedMatrix.forceNat b.early fun be => k (⟨am, ae⟩, ⟨bm, be⟩)

private theorem lownerForceRead_eq {β : Type} (r : LownerArmSide × LownerArmSide)
    (k : LownerArmSide × LownerArmSide → β) : lownerForceRead r k = k r := by
  rcases r with ⟨⟨am, ae⟩, ⟨bm, be⟩⟩
  simp only [lownerForceRead, lownerForceMoments_eq, CatalanCore.Linalg.PackedMatrix.forceNat_eq]

private def lownerArmReadTable (read : LownerArmReadKey → LownerArmSide × LownerArmSide) :
    List LownerArmReadKey → List (LownerArmReadKey × (LownerArmSide × LownerArmSide))
  | [] => []
  | key :: keys => lownerForceRead (read key) fun value =>
    (key, value) :: lownerArmReadTable read keys

private theorem lownerArmReadTable_eq
    (read : LownerArmReadKey → LownerArmSide × LownerArmSide) (keys : List LownerArmReadKey) :
    lownerArmReadTable read keys = keys.map (fun k => (k, read k)) := by
  induction keys with
  | nil => rfl
  | cons key keys ih => simp only [lownerArmReadTable, lownerForceRead_eq, ih, List.map_cons]

private def lownerLookupRead {α β : Type} [DecidableEq α] (read : α → β)
    (table : List (α × β)) (key : α) : β :=
  match table.find? (fun a => decide (a.1 = key)) with
  | some entry => entry.2
  | none => read key

private theorem lownerLookupRead_eq {α β : Type} [DecidableEq α] (read : α → β)
    (keys : List α) (key : α) :
    lownerLookupRead read (keys.map fun k => (k, read k)) key = read key := by
  unfold lownerLookupRead
  split
  · rename_i entry hFound
    have hk : entry.1 = key :=
      of_decide_eq_true (List.find?_some (p := fun p : α × β => decide (p.1 = key)) hFound)
    obtain ⟨actual, _, ha⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hFound)
    rw [← ha] at hk ⊢
    exact congrArg read hk
  · rfl

/-- One table of block reads for a class of indices with fixed digit and early support.
    Both parity scores and every level reuse the same table entry. -/
@[irreducible]
def lownerArmIndicesTerms (debit : ℚ) (indices : List LownerFormulaIndex) (periods : ℕ)
    (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    List GuardedAffineInterval :=
  let key := fun i w => lownerWindowKey i heads sources w
  let read := lownerReadWindowKey periods sources
  let keys := (indices.flatMap fun i => i.groups.windows.map (key i)).eraseDups
  let table := lownerArmReadTable read keys
  let paired := lownerArmPaired sources
  indices.flatMap fun i =>
    let counts := i.groups.windows.map fun w =>
      lownerApplyWindowRead paired w (lownerLookupRead read table (key i w))
    lownerWinningTerms i.band (lownerArmCandidateForms debit counts)

theorem lownerArmIndicesTerms_eq_reference (debit : ℚ) (indices : List LownerFormulaIndex)
    (periods : ℕ) (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit)) :
    lownerArmIndicesTerms debit indices periods heads sources =
      indices.flatMap (fun i => lownerArmIndexTerms debit i i.groups periods heads sources) := by
  simp only [lownerArmIndicesTerms, lownerArmIndexTerms, lownerArmReadTable_eq, lownerLookupRead_eq]

#print axioms lownerArmIndicesTerms_eq_reference

end CatalanCore.Uniform.Content.Generic.UR
