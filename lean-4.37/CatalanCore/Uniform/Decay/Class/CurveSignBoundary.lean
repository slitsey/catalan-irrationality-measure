module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

inductive Sign
  | neg | zero | pos
  deriving DecidableEq

def Sign.Holds (sign : Sign) (x : ℝ) : Prop :=
  match sign with
  | .neg => x < 0
  | .zero => x = 0
  | .pos => 0 < x

def Ordered (relation : Ordering) (x y : ℝ) : Prop :=
  match relation with
  | .lt => x < y
  | .eq => x = y
  | .gt => y < x

structure RationalBounds where
  lower : ℚ
  upper : ℚ

def RationalBounds.Contains (box : RationalBounds) (x : ℝ) : Prop :=
  (box.lower : ℝ) ≤ x ∧ x ≤ (box.upper : ℝ)

def BoundaryValueCheck.zeroBounds : RationalBounds := ⟨0, 0⟩

def BoundaryValueCheck.checkBoxComparison (relation : Ordering) (left right : RationalBounds) : Bool :=
  match relation with
  | .lt => decide (left.upper < right.lower)
  | .eq => decide (left.lower = left.upper ∧ right.lower = right.upper ∧ left.lower = right.lower)
  | .gt => decide (right.upper < left.lower)

private theorem checkBoxComparison_sound (relation : Ordering) (left right : RationalBounds)
    {x y : ℝ} (hx : left.Contains x) (hy : right.Contains y)
    (accepted : BoundaryValueCheck.checkBoxComparison relation left right = true) : Ordered relation x y := by
  cases relation with
  | lt =>
    have h : left.upper < right.lower := of_decide_eq_true accepted
    exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le ((Rat.cast_lt (K := ℝ)).2 h) hy.1)
  | eq =>
    have h : left.lower = left.upper ∧ right.lower = right.upper ∧ left.lower = right.lower :=
      of_decide_eq_true accepted
    have hx' : x = (left.lower : ℝ) :=
      le_antisymm (by simpa only [← h.1] using hx.2) hx.1
    have hy' : y = (right.lower : ℝ) :=
      le_antisymm (by simpa only [← h.2.1] using hy.2) hy.1
    change x = y
    rw [hx', hy', h.2.2]
  | gt =>
    have h : right.upper < left.lower := of_decide_eq_true accepted
    exact lt_of_le_of_lt hy.2 (lt_of_lt_of_le ((Rat.cast_lt (K := ℝ)).2 h) hx.1)

/-- A certificate for a comparison through an enclosure of the actual difference. -/
structure MarkedScalarFact where
  lhs : Nat
  rhs : Nat
  relation : Ordering
  difference : RationalBounds

structure ScalarComparison where
  lhs : Nat
  rhs : Nat
  relation : Ordering
  identity : Option Nat := none

structure BoundaryValueData where
  bounds : Array RationalBounds
  markedFacts : Array MarkedScalarFact
  comparisons : Array ScalarComparison

/-- The scalar interpretation from the solved chart. Point and difference memberships
are supplied by the enclosure producer. -/
def BoundaryValueData.Bound (data : BoundaryValueData) (value : Nat → ℝ) : Prop :=
  (∀ (i : Nat) (box : RationalBounds), data.bounds.toList[i]? = some box → box.Contains (value i)) ∧
  (∀ (i : Nat) (fact : MarkedScalarFact), data.markedFacts.toList[i]? = some fact →
    fact.difference.Contains (value fact.lhs - value fact.rhs))

def BoundaryValueData.Correct (data : BoundaryValueData) (value : Nat → ℝ) : Prop :=
  ∀ comparison ∈ data.comparisons.toList,
    Ordered comparison.relation (value comparison.lhs) (value comparison.rhs)

def BoundaryValueCheck.checkMarkedScalarFact (data : BoundaryValueData) (fact : MarkedScalarFact) : Bool :=
  decide (fact.lhs < data.bounds.size ∧ fact.rhs < data.bounds.size) &&
    decide (fact.difference.lower ≤ fact.difference.upper) &&
    BoundaryValueCheck.checkBoxComparison fact.relation fact.difference BoundaryValueCheck.zeroBounds

def BoundaryValueCheck.checkScalarComparison (data : BoundaryValueData) (c : ScalarComparison) : Bool :=
  match data.bounds.toList[c.lhs]?, data.bounds.toList[c.rhs]? with
  | some left, some right =>
    match c.identity with
    | none => BoundaryValueCheck.checkBoxComparison c.relation left right
    | some index =>
      match data.markedFacts.toList[index]? with
      | some fact => decide (fact.lhs = c.lhs ∧ fact.rhs = c.rhs ∧ fact.relation = c.relation)
      | none => false
  | _, _ => false

/-- Check the finite comparisons at named scalar values used in §§2 and 6. -/
def checkBoundaryValues (data : BoundaryValueData) : Bool :=
  data.bounds.toList.all (fun box => decide (box.lower ≤ box.upper)) &&
    data.markedFacts.toList.all (BoundaryValueCheck.checkMarkedScalarFact data) &&
    data.comparisons.toList.all (BoundaryValueCheck.checkScalarComparison data)

private theorem ordered_of_difference (relation : Ordering) (x y : ℝ)
    (h : Ordered relation (x - y) 0) : Ordered relation x y := by
  cases relation with
  | lt => exact sub_neg.mp h
  | eq => exact sub_eq_zero.mp h
  | gt => exact sub_pos.mp h

theorem checkBoundaryValues_sound (data : BoundaryValueData) (value : Nat → ℝ)
    (bound : data.Bound value) (accepted : checkBoundaryValues data = true) :
    data.Correct value := by
  simp only [checkBoundaryValues, Bool.and_eq_true, List.all_eq_true] at accepted
  intro comparison hComparison
  have hCheck := accepted.2 comparison hComparison
  cases hLeft : data.bounds.toList[comparison.lhs]? with
  | none => simp [BoundaryValueCheck.checkScalarComparison, hLeft] at hCheck
  | some left =>
    cases hRight : data.bounds.toList[comparison.rhs]? with
    | none => simp [BoundaryValueCheck.checkScalarComparison, hLeft, hRight] at hCheck
    | some right =>
      cases hIdentity : comparison.identity with
      | none =>
        have hBoxes : BoundaryValueCheck.checkBoxComparison comparison.relation left right = true := by
          simpa [BoundaryValueCheck.checkScalarComparison, hLeft, hRight, hIdentity] using hCheck
        exact checkBoxComparison_sound comparison.relation left right
          (bound.1 _ _ hLeft) (bound.1 _ _ hRight) hBoxes
      | some i =>
        cases hFact : data.markedFacts.toList[i]? with
        | none => simp [BoundaryValueCheck.checkScalarComparison, hLeft, hRight, hIdentity, hFact] at hCheck
        | some fact =>
          have hRelation : fact.lhs = comparison.lhs ∧ fact.rhs = comparison.rhs ∧
              fact.relation = comparison.relation := by
            simpa [BoundaryValueCheck.checkScalarComparison, hLeft, hRight, hIdentity, hFact] using hCheck
          have hChecked := accepted.1.2 fact (List.mem_of_getElem? hFact)
          simp only [BoundaryValueCheck.checkMarkedScalarFact, Bool.and_eq_true] at hChecked
          have hBoxes := hChecked.2
          have hZero : BoundaryValueCheck.zeroBounds.Contains (0 : ℝ) := by simp [RationalBounds.Contains, BoundaryValueCheck.zeroBounds]
          have h := ordered_of_difference fact.relation (value fact.lhs) (value fact.rhs)
            (checkBoxComparison_sound fact.relation fact.difference BoundaryValueCheck.zeroBounds
              (bound.2 _ _ hFact) hZero hBoxes)
          simpa only [hRelation.1, hRelation.2.1, hRelation.2.2] using h

end CatalanCore.Uniform.Decay.Class.CurveSign
