module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaBlock
public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- A local ordinary Löwner key within one fixed list of term prefixes. A missing
    digit bit excludes the term from the block. The other bits specify whether its
    first phase lies below this window. Weights and ordinals are attached separately. -/
structure LownerOrdinaryWindowKey where
  lower : ℕ
  upper : ℕ
  digitBits : List (Option Bool)
  beforeFirst : Bool
  regular : ℚ
  deriving DecidableEq

/-- Use the selected-depth terms for digits. All supplied phases enter the early
    predicate and the regular sum. An unreachable phase omitted from the base view
    cannot precede a present label. -/
def lownerOrdinaryWindowKey (bounds : LownerLabelBounds) (window : LownerFormulaWindow)
    (terms : List LownerHurwitzTerm) (depth : ℕ) (included : ℕ → Bool) :
    LownerOrdinaryWindowKey :=
  let below (t : LownerHurwitzTerm) := decide (t.phase < 1) && window.cutBelow t.label
  ⟨bounds.lower, bounds.upper,
    terms.map (fun t => if included t.label && (t.order == depth) then some (below t) else none),
    !(terms.any below), (terms.foldl (fun v t => if below t then v + t.coefficient else v) 0)⟩

/-- The parity-zero local block. The other parity interchanges the two label sides. -/
structure LownerOrdinaryBlock where
  rows : List ℕ
  columns : List ℕ
  digits : Array LownerDigit
  zeroRows : List ℕ
  zeroColumns : List ℕ
  earlyRows : List ℕ
  earlyColumns : List ℕ
  loneBeforePole : Bool
  regular : ℚ

def LownerOrdinaryBlock.digit (B : LownerOrdinaryBlock) (j : ℕ) : LownerDigit :=
  B.digits[j]?.getD LownerDigit.zero

def LownerOrdinaryBlock.entry (B : LownerOrdinaryBlock) (i j : ℕ) : ℚ :=
  lownerBlockEntry B.digit i j

/-- B25's counted rank, computed from its two zero masks. -/
def LownerOrdinaryBlock.countedRank (B : LownerOrdinaryBlock) : ℕ :=
  min (B.rows.length - B.zeroRows.length) (B.columns.length - B.zeroColumns.length)

def LownerOrdinaryBlock.countedNullities (B : LownerOrdinaryBlock) : ℕ × ℕ :=
  (B.columns.length - B.countedRank, B.rows.length - B.countedRank)

private def readOrdinaryDigits (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (key : LownerOrdinaryWindowKey) : Array LownerDigit :=
  let active := (sources.zip key.digitBits).filterMap fun (entry, bit) =>
    bit.map fun b => (entry.2, b)
  ((List.range key.upper).map fun j =>
    active.foldl (fun acc (ds, b) =>
      acc.add (ds[j + if b then 1 else 0]?.getD LownerDigit.zero)) LownerDigit.zero).toArray

/-- Read the common block once. The ordinary singleton condition includes an empty
    opposite side and is applied only to the higher early mask. -/
@[irreducible]
def lownerOrdinaryReadBlock (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (key : LownerOrdinaryWindowKey) : LownerOrdinaryBlock :=
  let bounds : LownerLabelBounds := ⟨key.lower, key.upper⟩
  let rows := bounds.labels 0
  let cols := bounds.labels 1
  let digits := readOrdinaryDigits sources key
  let digit (j : ℕ) := digits[j]?.getD LownerDigit.zero
  let entry := lownerBlockEntry digit
  let zr := rows.filter fun i => cols.all fun j => entry i j == 0
  let zc := cols.filter fun j => rows.all fun i => entry i j == 0
  let er := zr.filter fun i => i == 0 && key.beforeFirst && cols.all (fun j => j == i)
  let ec := zc.filter fun j => j == 0 && key.beforeFirst && rows.all (fun i => i == j)
  ⟨rows, cols, digits, zr, zc, er, ec, key.upper == 1 && key.beforeFirst, key.regular⟩

/-- The untrimmed or early-trimmed joint frame. Both moment loads use the very same
    digits as the selected block. -/
def LownerOrdinaryBlock.jointFrame (B : LownerOrdinaryBlock) (trimmed : Bool) :
    LownerJointFrame ℚ :=
  let rows := if trimmed then B.rows.filter (fun i => !B.earlyRows.contains i) else B.rows
  let cols := if trimmed then B.columns.filter (fun j => !B.earlyColumns.contains j) else B.columns
  let load (j : ℕ) : ℚ × ℚ := (1, (B.digit j).value)
  ⟨cols.map load, rows.map fun i => ⟨load i, cols.map (B.entry i)⟩⟩

structure LownerOrdinaryJointRead where
  full : List (ℚ × ℚ) × List (ℚ × ℚ)
  trimmed : List (ℚ × ℚ) × List (ℚ × ℚ)

/-- Reuse the full moments for L2 when the early trim is empty. For L2+ use full. -/
@[irreducible]
def LownerOrdinaryBlock.readMoments (B : LownerOrdinaryBlock) : LownerOrdinaryJointRead :=
  let full := lownerJointMoments (B.jointFrame false)
  if B.earlyRows.isEmpty && B.earlyColumns.isEmpty then ⟨full, full⟩
  else ⟨full, lownerJointMoments (B.jointFrame true)⟩

def LownerOrdinaryBlock.readMomentsReference (B : LownerOrdinaryBlock) :
    LownerOrdinaryJointRead :=
  let read (trimmed : Bool) := (lownerJointMomentsReference (B.jointFrame trimmed)).getD ([], [])
  ⟨read false, read true⟩

theorem LownerOrdinaryBlock.readMoments_eq_reference (B : LownerOrdinaryBlock) :
    B.readMoments = B.readMomentsReference := by
  unfold LownerOrdinaryBlock.readMoments LownerOrdinaryBlock.readMomentsReference
  split
  · rename_i h
    obtain ⟨hr, hc⟩ := Bool.and_eq_true_iff.mp h
    have hr' := List.isEmpty_iff.mp hr
    have hc' := List.isEmpty_iff.mp hc
    have hf : B.jointFrame true = B.jointFrame false := by
      simp [LownerOrdinaryBlock.jointFrame, hr', hc']
    simp only [hf, lownerJointMoments_eq_reference]
  · simp only [lownerJointMoments_eq_reference]

/-- One value for each distinct local key. Branch-specific weights and token
    ordinals are outside the shared table. -/
@[irreducible]
def lownerOrdinaryTable {α : Type} (read : LownerOrdinaryWindowKey → α)
    (keys : List LownerOrdinaryWindowKey) : List (LownerOrdinaryWindowKey × α) :=
  keys.eraseDups.map fun k => (k, read k)

def lownerOrdinaryLookup {α : Type} (read : LownerOrdinaryWindowKey → α)
    (table : List (LownerOrdinaryWindowKey × α)) (key : LownerOrdinaryWindowKey) : α :=
  match table.find? (fun e => decide (e.1 = key)) with
  | none => read key
  | some e => e.2

theorem lownerOrdinaryLookup_eq {α : Type} (read : LownerOrdinaryWindowKey → α)
    (keys : List LownerOrdinaryWindowKey) (key : LownerOrdinaryWindowKey) :
    lownerOrdinaryLookup read (lownerOrdinaryTable read keys) key = read key := by
  unfold lownerOrdinaryLookup lownerOrdinaryTable
  split
  · rfl
  · rename_i entry hFound
    have hk : entry.1 = key := of_decide_eq_true
      (List.find?_some (p := fun e : LownerOrdinaryWindowKey × α => decide (e.1 = key)) hFound)
    obtain ⟨actual, _, ha⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hFound)
    rw [← ha] at hk ⊢
    exact congrArg read hk

#print axioms LownerOrdinaryBlock.readMoments_eq_reference
#print axioms lownerOrdinaryLookup_eq

end CatalanCore.Uniform.Content.Generic.UR
