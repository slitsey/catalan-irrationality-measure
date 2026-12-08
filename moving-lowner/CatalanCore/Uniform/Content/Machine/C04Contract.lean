module

public import CatalanCore.Uniform.Content.Generic.UR.MasterFormulaContent

@[expose] public section

/-! Shared one-sided and integer-witness C04 contracts, relocated without statement changes. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open Filter
open scoped Topology

def MasterC04LowerBound (V : WithTop ℚ) (C : ℝ) (n p : ℕ) : Prop :=
  ((-(C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) / Real.log p : ℝ) : EReal) ≤ valE V

def GuardedFormulaExceptional (scale : ℕ → ℕ) (X : ℝ)
    (special : Finset ℕ) (V : ℕ → ℕ → WithTop ℤ) : Prop :=
  ∃ E C Cbad : ℝ, 0 ≤ C ∧ 0 ≤ Cbad ∧
    ∀ (k p : ℕ) [Fact p.Prime], 0 < scale k →
      let n := scale k
      p ∉ special → (p : ℝ) ≤ (n : ℝ) * X →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ V n p ∧
        |(w : ℝ)| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1)) ∧
        (E * (n : ℝ) < (p : ℝ) ^ 2 → |(w : ℝ)| ≤ Cbad * n)

#print axioms MasterC04LowerBound
#print axioms GuardedFormulaExceptional

end CatalanCore.Uniform.Content.Generic.UR
