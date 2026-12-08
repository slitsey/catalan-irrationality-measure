module

public import CatalanCore.Uniform.Decay.Class.CurveSignRealTable
public import CatalanCore.Uniform.Decay.Class.CurveSignData

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open CatalanCore.Uniform.Decay.CurveSign
open Set

/-- Signs on one exact real bank. A crossing keeps its unique actual
abscissa and the strict signs on both sides. -/
inductive RealTraceSignReading (u : ℝ → ℝ) (a b : EReal) (level : ℝ) : Prop
  | negative (sign : ∀ x ∈ realOpenInterval a b, u x < level)
  | positive (sign : ∀ x ∈ realOpenInterval a b, level < u x)
  | equal (sign : EqOn u (fun _ => level) (realOpenInterval a b))
  | increasing (crossing : ∃! c, c ∈ realOpenInterval a b ∧ u c = level ∧
      ∀ x ∈ realOpenInterval a b, (u x < level ↔ x < c) ∧ (level < u x ↔ c < x))
  | decreasing (crossing : ∃! c, c ∈ realOpenInterval a b ∧ u c = level ∧
      ∀ x ∈ realOpenInterval a b, (level < u x ↔ x < c) ∧ (u x < level ↔ c < x))

theorem realTrace_signReading {u : ℝ → ℝ} {a b left right : EReal} (level : ℝ)
    (reading : RealTraceReading u a b left right) : RealTraceSignReading u a b level := by
  cases reading with
  | constant c eq =>
    rcases lt_trichotomy c level with less | equal | greater
    · exact .negative (fun x hx => eq hx ▸ less)
    · exact .equal (fun x hx => (eq hx).trans equal)
    · exact .positive (fun x hx => eq hx ▸ greater)
  | increasing trace range =>
    have signs := realTrace_level_crossing_increasing (level := level) trace range
    by_cases low : (level : EReal) ≤ left
    · exact .positive (signs.2.1 low)
    · by_cases high : right ≤ (level : EReal)
      · exact .negative (signs.2.2 high)
      · exact .increasing (signs.1.mpr ⟨lt_of_not_ge low, lt_of_not_ge high⟩)
  | decreasing trace range =>
    have signs := realTrace_level_crossing_decreasing (level := level) trace range
    by_cases low : (level : EReal) ≤ right
    · exact .positive (signs.2.1 low)
    · by_cases high : left ≤ (level : EReal)
      · exact .negative (signs.2.2 high)
      · exact .decreasing (signs.1.mpr ⟨lt_of_not_ge low, lt_of_not_ge high⟩)

inductive RealTraceMark
  | bottom
  | scalar (name : Nat)
  | top

noncomputable def RealTraceMark.eval (value : Nat → ℝ) : RealTraceMark → EReal
  | .bottom => ⊥
  | .scalar name => (value name : EReal)
  | .top => ⊤

inductive RealTraceCellSource
  | identity (receipt : Nat)
  | candidate (row : Nat)

structure RealTraceBankPlan where
  cells : ℕ
  cuts : Fin (cells + 1) → RealTraceMark
  levels : Fin (cells + 1) → RealTraceMark
  ordinary : Fin (cells + 1) → Bool
  phase : Fin cells → Option Nat
  source : Fin cells → RealTraceCellSource
  target : Nat

structure RealTracePlan where
  banks : Array RealTraceBankPlan

/-- The geometric point and limit bindings of a marked real bank. The
adjacent monotone or identity readings enter separately from their checked
candidate or identity branches. -/
structure RealTraceBankGeometry {X : Type*} [TopologicalSpace X] (curve : SolvedMarkedCurve X)
    (bank : RealTraceBankPlan) (value : Nat → ℝ) where
  point : ℝ → X
  ordered : StrictMono (fun i => (bank.cuts i).eval value)
  projected : ∀ x ∈ realOpenInterval ((bank.cuts 0).eval value) ((bank.cuts (Fin.last bank.cells)).eval value),
    curve.projection (point x) = (x : ℂ)
  ordinaryValue : ∀ i (x : ℝ), bank.ordinary i = true → (bank.cuts i).eval value = (x : EReal) →
    (bank.levels i).eval value = (curve.u (point x) : EReal)
  leftLimit : ∀ i : Fin bank.cells, realTraceLimit (curve.u ∘ point)
    ((bank.cuts i.castSucc).eval value) ((bank.cuts i.succ).eval value)
    ((bank.cuts i.castSucc).eval value) ((bank.levels i.castSucc).eval value)
  rightLimit : ∀ i : Fin bank.cells, realTraceLimit (curve.u ∘ point)
    ((bank.cuts i.castSucc).eval value) ((bank.cuts i.succ).eval value)
    ((bank.cuts i.succ).eval value) ((bank.levels i.succ).eval value)
  phases : ∀ i : Fin bank.cells, ∀ id, bank.phase i = some id →
    ∀ x ∈ realOpenInterval ((bank.cuts i.castSucc).eval value) ((bank.cuts i.succ).eval value),
      (curve.phase (point x)).im = value id

structure RealTraceBankReading {X : Type*} [TopologicalSpace X] (curve : SolvedMarkedCurve X)
    (bank : RealTraceBankPlan) (value : Nat → ℝ) extends RealTraceBankGeometry curve bank value where
  reading : ∀ i : Fin bank.cells, RealTraceReading (curve.u ∘ point)
    ((bank.cuts i.castSucc).eval value) ((bank.cuts i.succ).eval value)
    ((bank.levels i.castSucc).eval value) ((bank.levels i.succ).eval value)

def SignedRealTrace {X : Type*} [TopologicalSpace X] (curve : SolvedMarkedCurve X)
    (plan : RealTracePlan) (value : Nat → ℝ) : Prop :=
  ∀ i : Fin plan.banks.size, Nonempty (RealTraceBankReading curve plan.banks[i] value)

theorem RealTraceBankReading.sign_on_cell {X : Type*} [TopologicalSpace X] {curve : SolvedMarkedCurve X}
    {bank : RealTraceBankPlan} {value : Nat → ℝ} (read : RealTraceBankReading curve bank value)
    (i : Fin bank.cells) : RealTraceSignReading (curve.u ∘ read.point)
      ((bank.cuts i.castSucc).eval value) ((bank.cuts i.succ).eval value) (value bank.target) :=
  realTrace_signReading (value bank.target) (read.reading i)

theorem RealTraceBankReading.unique_cell {X : Type*} [TopologicalSpace X] {curve : SolvedMarkedCurve X}
    {bank : RealTraceBankPlan} {value : Nat → ℝ} (read : RealTraceBankReading curve bank value)
    {x : ℝ} (inside : x ∈ realOpenInterval ((bank.cuts 0).eval value) ((bank.cuts (Fin.last bank.cells)).eval value))
    (unmarked : ∀ j, (x : EReal) ≠ (bank.cuts j).eval value) :
    ∃! i : Fin bank.cells, x ∈ realOpenInterval ((bank.cuts i.castSucc).eval value) ((bank.cuts i.succ).eval value) :=
  exists_unique_realTrace_cell (fun i => (bank.cuts i).eval value) read.ordered inside unmarked

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.realTrace_signReading
