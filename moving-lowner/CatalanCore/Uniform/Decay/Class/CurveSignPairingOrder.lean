module

public import CatalanCore.Uniform.Decay.Class.CurveSignPairingCells

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

/-- Cells and the two ordered lists of regular strip ends. A germ identifier
records its bank and local side even when two germs have the same projection. -/
structure OrderedStrip where
  cells : List VerticalCellLevels
  leftGerms : List Nat
  rightGerms : List Nat

structure StripEdge where
  cell : VerticalCellLevels
  leftGerm : Nat
  rightGerm : Nat

def OrderedStrip.crossingCells (strip : OrderedStrip) (values : BoundaryValueData) :
    List VerticalCellLevels :=
  strip.cells.filter (verticalCellCrosses values)

def OrderedStrip.edges (strip : OrderedStrip) (values : BoundaryValueData) : List StripEdge :=
  ((strip.crossingCells values).zip strip.leftGerms).zipWith
    (fun source target => ⟨source.1, source.2, target⟩) strip.rightGerms

/-- Match each crossing to the section germs of the same ordered rank. -/
def checkOrderedStrip (strip : OrderedStrip) (values : BoundaryValueData) : Bool :=
  strip.cells.all (checkVerticalCellLabels values) &&
    decide (strip.leftGerms.length = (strip.crossingCells values).length ∧
      strip.rightGerms.length = (strip.crossingCells values).length ∧
      strip.leftGerms.Nodup ∧ strip.rightGerms.Nodup)

theorem orderedStrip_edges_lookup (strip : OrderedStrip) (values : BoundaryValueData)
    (index : Nat) :
    (strip.edges values)[index]? =
      (match (strip.crossingCells values)[index]?, strip.leftGerms[index]?,
          strip.rightGerms[index]? with
        | some cell, some left, some right => some ⟨cell, left, right⟩
        | _, _, _ => none) := by
  unfold OrderedStrip.edges
  simp only [List.getElem?_zipWith, List.zip]
  cases (strip.crossingCells values)[index]? <;> cases strip.leftGerms[index]? <;>
    cases strip.rightGerms[index]? <;> rfl

/-- The Boolean check verifies every local label and the complete finite
ordered edge count. The analytic strip and section lemmas interpret the
crossing cells and the two germ lists. -/
theorem checkOrderedStrip_sound (strip : OrderedStrip) (values : BoundaryValueData)
    (accepted : checkOrderedStrip strip values = true) :
    (∀ cell ∈ strip.cells, checkVerticalCellLabels values cell = true) ∧
      (strip.edges values).length = (strip.crossingCells values).length ∧
      strip.leftGerms.Nodup ∧ strip.rightGerms.Nodup := by
  simp only [checkOrderedStrip, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨hlabels, hleft, hright, hleftUnique, hrightUnique⟩ := accepted
  exact ⟨hlabels, by simp only [OrderedStrip.edges, List.length_zipWith, List.length_zip,
      hleft, hright, min_self], hleftUnique, hrightUnique⟩


private def exampleValues : BoundaryValueData :=
  { bounds := #[⟨-1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩]
    markedFacts := #[]
    comparisons := #[⟨0, 2, .lt, none⟩, ⟨1, 2, .gt, none⟩] }

private def exampleStrip : OrderedStrip :=
  ⟨[⟨0, 1, 2, 0, 1, .increasing⟩], [7], [13]⟩

example : (checkBoundaryValues exampleValues && checkOrderedStrip exampleStrip exampleValues) =
    true := by
  decide +kernel

example : ((exampleStrip.edges exampleValues).map
    (fun edge => (edge.leftGerm, edge.rightGerm))) = [(7, 13)] := by
  decide +kernel

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.checkOrderedStrip_sound

