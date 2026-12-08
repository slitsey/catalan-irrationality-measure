module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

/-!
# The translated moving-arm Löwner design (HOL `moving_b5h_arm`)

HOL describes a translated Löwner frame by the descriptor
`moving_b5h_arm` (`readoff/universal/moving_binding.py`, `describe`):
- order-one terms `(a, w)` with distinct shifts `a ∈ (0, 1]` and nonzero weights summing to `0`;
- the alternating suffix `σ ∈ (0, 1/3]`;
- the default moves `drift` (for denominator 2) and `unit_drift` (for denominator 1);
- per-arm moves `arm_moves`, overriding the defaults, on shifts that occur among the terms.

All positions are in total-size coordinates `x = p/n`. `compile_source` emits the native point form
with pairing `moving_b5h_arm` and these values; `leading` reads its counted-layer rate.

`MovingArmDesign.Covers` is exactly the guard of `moving_binding.describe`. The extra field `depth`
is the paired-deletion depth of the compiled determinant family; HOL's descriptor leaves it to the
selector schedule, so it is not part of the guard.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- HOL's `moving_b5h_arm` descriptor. -/
structure MovingArmDesign where
  terms : List (ℚ × ℚ)
  suffix : ℚ
  drift : ℚ := 0
  unitDrift : ℚ := 0
  armMoves : List (ℚ × ℚ) := []
  depth : ℕ := 0

namespace MovingArmDesign

variable (D : MovingArmDesign)

/-- The shifts of the terms. -/
def shifts : List ℚ := D.terms.map Prod.fst

/-- The move of the arm at shift `a`: its explicit arm move if present, else the default move of
its denominator (HOL's `shift_of`: `drift` at denominator 2, `unit_drift` at 1, otherwise 0). -/
def moveOf (a : ℚ) : ℚ :=
  match D.armMoves.find? (fun g => g.1 == a) with
  | some g => g.2
  | none => if a.den = 2 then D.drift else if a.den = 1 then D.unitDrift else 0

/-- The guard of `moving_binding.describe`. -/
def Covers : Prop :=
  2 ≤ D.terms.length ∧ (∀ t ∈ D.terms, t.2 ≠ 0) ∧ (∀ t ∈ D.terms, 0 < t.1 ∧ t.1 ≤ 1) ∧
    D.shifts.Nodup ∧ (D.terms.map Prod.snd).sum = 0 ∧ 0 ≤ D.drift ∧ 0 ≤ D.unitDrift ∧
    0 < D.suffix ∧ D.suffix ≤ 1 / 3 ∧
    (∀ g ∈ D.armMoves, g.1 ∈ D.shifts ∧ 0 ≤ g.2)

instance : Decidable D.Covers := by unfold Covers shifts; infer_instance

/-- The descriptor values, as HOL's point form records them. -/
def params : List (String × Param) :=
  [("drift", .rat D.drift), ("unit_drift", .rat D.unitDrift), ("suffix", .rat D.suffix),
    ("terms", .list (D.terms.map fun t => .list [.rat t.1, .rat t.2])),
    ("arm_moves", .dict (D.armMoves.map fun g => (toString g.1, .rat g.2))),
    ("depth", .int D.depth)]

/-- HOL's `compile_source`: the native point form with pairing `moving_b5h_arm`. -/
def compile : PointForm :=
  { pairing := .named "moving_b5h_arm", scale := "n", provenance := D.params }

theorem compile_pairing : D.compile.pairing.name = "moving_b5h_arm" := rfl

end MovingArmDesign

end CatalanCore.Uniform.Content.Generic.HOL
