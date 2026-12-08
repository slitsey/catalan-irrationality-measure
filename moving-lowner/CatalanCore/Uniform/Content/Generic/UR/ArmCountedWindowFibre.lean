module

public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmFibreCandidate
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSimple
public import Mathlib.Data.List.Nodup

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Matrix

/-- The counted rational block with the parity orientation of one actual
residue. Both its rows and columns are period labels. -/
def armCountedWindowFibre (a : LownerArmClass) (i : LownerFormulaIndex) (w : LownerFormulaWindow)
    (parity : ℕ) : ArmFibreClass :=
  let B := armCountedWindowBounds i w
  let rows := (B.labels (parity % 2)).toFinset
  let cols := (B.labels ((parity + 1) % 2)).toFinset
  let digits := armCountedWindowDigit i w a.periods a.prefixes
  ⟨rows, cols, fun r c => lownerBlockEntry digits r.val c.val,
    fun j => (digits j).value,
    fun j => armCountedWindowEarly i w (a.heads.map LownerArmHead.label) j = true,
    lownerArmPaired a.prefixes⟩

/-- The range and alternating tail lists contain no repeated periods. -/
theorem armCounted_labels_nodup (B : LownerLabelBounds) (b : ℕ) :
    (B.labels b).Nodup := by
  rw [LownerLabelBounds.labels]
  dsimp only
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_range, ?_, ?_⟩
  · refine List.Nodup.map ?_ List.nodup_range
    intro x y he
    change B.lower + (if B.lower % 2 = b % 2 then 0 else 1) + 2 * x =
      B.lower + (if B.lower % 2 = b % 2 then 0 else 1) + 2 * y at he
    omega
  · apply List.disjoint_left.mpr
    intro i hi h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    have hn := List.mem_range.mp hi
    omega

/-- The two possible residue parities transpose the same rational block,
with no change in its digit or early tests. -/
theorem armCountedWindowFibre_swap (a : LownerArmClass) (i : LownerFormulaIndex)
    (w : LownerFormulaWindow) :
    let A := armCountedWindowFibre a i w 0
    let B := armCountedWindowFibre a i w 1
    B.rows = A.columns ∧ B.columns = A.rows ∧
      B.level = A.level ∧ B.beforePole = A.beforePole ∧
      ∀ (r : B.rows) (c : B.columns), B.block r c = A.block c r := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro r c
  exact lownerBlockEntry_swap _ _ _

#print axioms armCounted_labels_nodup
#print axioms armCountedWindowFibre_swap

end CatalanCore.Uniform.Content.Generic.UR
