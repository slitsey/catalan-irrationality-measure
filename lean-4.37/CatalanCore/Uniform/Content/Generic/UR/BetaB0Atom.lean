module

public import CatalanCore.Uniform.Content.Generic.UR.BetaAtomIdx
public import CatalanCore.Uniform.Content.Generic.Eval.KernelKit

/-! # Beta B0: the kernel-form (List) atoms and their equations to the law's atoms

Contract v2.1 §2: no `Finset`, sort or well-founded recursion on the path the root's kernel check
reduces.  The B0 evaluator reads atoms through `betaB0Atom` (List form); `betaB0Atom_eq` proves each
equal to the reference atom `betaIdxAtom` of `BetaAtomIdx` (Finset form, proof side only).

Index kinds used by B0: `full`, `f2` (pure covector rows), `line` and `plane` (combined atoms), the
line (plane) pivoted at plus position `m` of `σ` with `J = σ.drop m` (`σ.take (m+1)`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL CatalanCore.Uniform.Content.Generic.Eval

noncomputable section

def betaB0Rows : List BetaModelRow := [.a, .l₁, .l₂, .b, .h₁, .h₂]

def betaB0Union {α : Type} [DecidableEq α] (x y : List α) : List α := kernelDedup (x ++ y)

def betaB0Inter {α : Type} [DecidableEq α] (x y : List α) : List α :=
  x.filter (fun a => decide (a ∈ y))

def betaB0Diff {α : Type} [DecidableEq α] (x y : List α) : List α :=
  x.filter (fun a => decide (a ∉ y))

def betaB0Subset {α : Type} [DecidableEq α] (x y : List α) : Bool :=
  x.all (fun a => decide (a ∈ y))

def betaB0Card {α : Type} [DecidableEq α] (x : List α) : ℕ := (kernelDedup x).length

theorem betaB0Union_eq {α : Type} [DecidableEq α] (x y : List α) :
    (betaB0Union x y).toFinset = x.toFinset ∪ y.toFinset := by
  ext v
  simp [betaB0Union, kernelDedup_eq_dedup]

theorem betaB0Inter_eq {α : Type} [DecidableEq α] (x y : List α) :
    (betaB0Inter x y).toFinset = x.toFinset ∩ y.toFinset := by
  ext v
  simp [betaB0Inter]

theorem betaB0Diff_eq {α : Type} [DecidableEq α] (x y : List α) :
    (betaB0Diff x y).toFinset = x.toFinset \ y.toFinset := by
  ext v
  simp [betaB0Diff]

theorem betaB0Subset_eq {α : Type} [DecidableEq α] (x y : List α) :
    betaB0Subset x y = true ↔ x.toFinset ⊆ y.toFinset := by
  simp [betaB0Subset, List.all_eq_true, Finset.subset_iff]

theorem betaB0Card_eq {α : Type} [DecidableEq α] (x : List α) :
    betaB0Card x = x.toFinset.card := by
  rw [betaB0Card, kernelDedup_eq_dedup, ← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  congr 1
  ext a
  simp

/-- The kernel-form signature of a type: dimension, active row lists, plus order. -/
structure BetaB0Sig where
  dimension : ℕ
  active : Fin 5 → List BetaModelRow
  plusOrder : List (Fin 3)

def BetaB0Sig.spec (D : BetaB0Sig) : BetaAtomSignature :=
  ⟨D.dimension, fun i => (D.active i).toFinset, D.plusOrder⟩

/-- Active rows after `i` cuts, as a list. -/
def betaB0Active (cuts : List (Fin 4)) (i : Fin 5) : List BetaModelRow :=
  let past := cuts.take i.val
  (if 1 ∈ past then [] else [.a]) ++
    (if 2 ∈ past then [] else [.l₁, .l₂]) ++
    (if 0 ∈ past then [.b] else []) ++
    (if 3 ∈ past then [.h₁, .h₂] else [])

theorem betaB0Active_eq (cuts : List (Fin 4)) (i : Fin 5) :
    (betaB0Active cuts i).toFinset = betaActiveAfter cuts i := by
  unfold betaB0Active betaActiveAfter
  dsimp only
  split_ifs <;> ext a <;> cases a <;> decide

/-- The signature of the type `(d, π, σ)`. -/
def betaB0Sig (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) : BetaB0Sig :=
  ⟨d, betaB0Active π, σ⟩

theorem betaB0Sig_spec (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) :
    (betaB0Sig d π σ).spec = ⟨d, betaActiveAfter π, σ⟩ := by
  unfold betaB0Sig BetaB0Sig.spec
  simp only [betaB0Active_eq]

def betaB0Rank (D : BetaB0Sig) (X : List BetaFunctional) : ℕ := min (betaB0Card X) D.dimension

def betaB0Meet (D : BetaB0Sig) (X Y : List BetaFunctional) : ℕ :=
  betaB0Rank D X + betaB0Rank D Y - betaB0Rank D (betaB0Union X Y)

theorem betaB0Rank_eq (D : BetaB0Sig) (X : List BetaFunctional) :
    betaB0Rank D X = betaUniformRank D.spec X.toFinset := by
  simp [betaB0Rank, betaUniformRank, BetaB0Sig.spec, betaB0Card_eq]

theorem betaB0Meet_eq (D : BetaB0Sig) (X Y : List BetaFunctional) :
    betaB0Meet D X Y = betaFlatMeet D.spec X.toFinset Y.toFinset := by
  simp [betaB0Meet, betaFlatMeet, betaB0Rank_eq, betaB0Union_eq]

def betaB0Prefix (D : BetaB0Sig) (i : ℕ) : List BetaFunctional :=
  (D.plusOrder.take i).map betaAtomCovector

theorem betaB0Prefix_eq (D : BetaB0Sig) (i : ℕ) :
    (betaB0Prefix D i).toFinset = betaCovectorPrefix D.spec i := rfl

/-- The `Y` prefix: first `i` plus labels, with or without the minus label. -/
def betaB0Y (D : BetaB0Sig) (x : Fin 4 × Bool) : List BetaFunctional :=
  if x.2 then betaMinusLabel :: betaB0Prefix D x.1.val else betaB0Prefix D x.1.val

theorem betaB0Y_eq (D : BetaB0Sig) (x : Fin 4 × Bool) :
    (betaB0Y D x).toFinset = betaLawY D.spec x := by
  unfold betaB0Y betaLawY
  split_ifs <;> simp [betaB0Prefix_eq]

def betaB0Labels (xs : List BetaModelRow) : List BetaFunctional := xs.map Sum.inl

theorem betaB0Labels_eq (xs : List BetaModelRow) :
    (betaB0Labels xs).toFinset = betaRowLabels xs.toFinset := by
  ext v
  simp [betaB0Labels, betaRowLabels]

/-- Kernel form of `betaRowAtom` (explicit three-term sums). -/
def betaB0RowAtom (D : BetaB0Sig) (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ) (capM : ℕ) :
    BetaEulerAtom :=
  let dL := fun i : Fin 3 =>
    (capL i : ℤ) - (if i.val = 0 then 0 else capL (Fin.ofNat 3 (i.val - 1)) : ℕ)
  ⟨-4 - (r : ℤ) + (dL 0 + dL 1 + dL 2) + (capM : ℤ),
    fun i => ((D.dimension - betaB0Card (D.active i) : ℕ) : ℤ) + (capA i : ℤ),
    fun j => 1 - ((if (D.plusOrder[0]?.getD 0).castSucc = j then dL 0 else 0) +
        (if (D.plusOrder[1]?.getD 0).castSucc = j then dL 1 else 0) +
        (if (D.plusOrder[2]?.getD 0).castSucc = j then dL 2 else 0)) -
      (if j = 3 then (capM : ℤ) else 0)⟩

theorem betaB0RowAtom_eq (D : BetaB0Sig) (r : ℕ) (capA : Fin 5 → ℕ) (capL : Fin 3 → ℕ)
    (capM : ℕ) : betaB0RowAtom D r capA capL capM = betaRowAtom D.spec r capA capL capM := by
  simp only [betaB0RowAtom, betaRowAtom, BetaB0Sig.spec, betaB0Card_eq, Fin.sum_univ_three]
  rfl

/-- The full row atom. -/
def betaB0FullAtom (D : BetaB0Sig) : BetaEulerAtom :=
  betaB0RowAtom D 0 (fun _ => 0) (fun _ => 0) 0

/-- The `F2` atom on the flat `rows(X) ∪ Y(i, m)`. -/
def betaB0F2Atom (D : BetaB0Sig) (X : List BetaModelRow) (i : Fin 4) (m : Bool) : BetaEulerAtom :=
  let U := betaB0Union (betaB0Labels X) (betaB0Y D (i, m))
  betaB0RowAtom D (betaB0Rank D U)
    (fun k => betaB0Meet D U (betaB0Labels (D.active k)))
    (fun j => betaB0Meet D U (betaB0Prefix D (j.val + 1)))
    (betaB0Meet D U [betaMinusLabel])

theorem betaB0F2Atom_eq (D : BetaB0Sig) (X : List BetaModelRow) (i : Fin 4) (m : Bool) :
    betaB0F2Atom D X i m =
      betaLawF2Atom D.spec (betaRowLabels X.toFinset ∪ betaLawY D.spec (i, m)) := by
  unfold betaB0F2Atom betaLawF2Atom
  rw [betaB0RowAtom_eq, ← betaB0Labels_eq, ← betaB0Y_eq, ← betaB0Union_eq, betaB0Rank_eq]
  congr 1
  · funext k
    rw [betaB0Meet_eq, betaB0Union_eq, betaB0Labels_eq, betaB0Labels_eq, betaB0Y_eq]
    simp [BetaB0Sig.spec]
  · funext j
    rw [betaB0Meet_eq, betaB0Union_eq, betaB0Labels_eq, betaB0Y_eq]
    rfl
  · rw [betaB0Meet_eq, betaB0Union_eq, betaB0Labels_eq, betaB0Y_eq]
    simp

/-! ### Combined atoms -/

def betaB0PosCoord (d : ℕ) (ε : Bool) (a : ℕ) : ℕ := betaCombPositiveCoordinate d ε a

def betaB0Free (D : BetaB0Sig) (i : Fin 5) : List BetaModelRow :=
  betaB0Diff betaB0Rows (D.active i)

def betaB0PlusCap (D : BetaB0Sig) (ε : Bool) (i : Fin 5) : ℕ :=
  betaCombPositiveCoordinate D.dimension ε (3 + betaB0Card (betaB0Free D i)) -
    betaCombPositiveCoordinate D.dimension ε (betaB0Card (betaB0Free D i))

theorem betaB0Rows_toFinset : betaB0Rows.toFinset = betaModelRows := by
  ext x
  cases x <;> decide

theorem betaB0PlusCap_eq (D : BetaB0Sig) (ε : Bool) (i : Fin 5) :
    betaB0PlusCap D ε i = betaCombPlusCapacity D.dimension ε (D.spec.active i) := by
  unfold betaB0PlusCap betaCombPlusCapacity betaB0Free
  rw [betaB0Card_eq, betaB0Diff_eq, betaB0Rows_toFinset]
  rfl

def betaB0CombAtom (D : BetaB0Sig) (ε dimU : ℕ) (cap : Fin 5 → ℕ) (bounds : Fin 4 → ℤ) :
    BetaEulerAtom :=
  ⟨0, fun i =>
    ((D.dimension - (betaB0Card (D.active i) + 4) : ℕ) : ℤ) + cap i +
      (if betaB0Card (D.active i) + 4 ≤ D.dimension then (ε : ℤ) else 0) - (dimU + ε : ℕ),
    fun j => bounds j + (if j = 3 then (ε : ℤ) else 0)⟩

theorem betaB0CombAtom_eq (D : BetaB0Sig) (ε dimU : ℕ) (cap : Fin 5 → ℕ) (bounds : Fin 4 → ℤ) :
    betaB0CombAtom D ε dimU cap bounds = betaCombAtom D.spec ε dimU cap bounds := by
  simp only [betaB0CombAtom, betaCombAtom, betaCombPointwise, BetaB0Sig.spec, betaB0Card_eq]
  congr 1
  funext i
  by_cases h : (D.active i).toFinset.card + 4 ≤ D.dimension <;> simp [h]

/-- The line pivoted at plus position `m`. -/
def betaB0LineAtom (D : BetaB0Sig) (ε : Bool) (X : List BetaModelRow) (m : ℕ) : BetaEulerAtom :=
  betaB0CombAtom D (if ε then 1 else 0) 1
    (fun i => if betaB0Subset X (betaB0Free D i) = true ∨ betaB0PlusCap D ε i = 3 then 1 else 0)
    (fun a => if a = ((D.plusOrder[m]?.getD 0).castSucc) then 1 else 0)

/-- The plane pivoted at plus position `m`. -/
def betaB0PlaneAtom (D : BetaB0Sig) (ε : Bool) (X : List BetaModelRow) (m : ℕ) : BetaEulerAtom :=
  betaB0CombAtom D (if ε then 1 else 0) 2
    (fun i => if betaB0Subset X (D.active i) = true ∨ betaB0PlusCap D ε i = 0
      then betaB0PlusCap D ε i else betaB0PlusCap D ε i - 1)
    (fun a => betaLawCombFullWeights a - (if a = ((D.plusOrder[m]?.getD 0).castSucc) then 1 else 0))

theorem betaB0LineAtom_eq (D : BetaB0Sig) (ε : Bool) (X : List BetaModelRow) (m : ℕ) :
    betaB0LineAtom D ε X m =
      betaLawLineAtom D.spec ε X.toFinset (D.plusOrder[m]?.getD 0) := by
  unfold betaB0LineAtom betaLawLineAtom
  rw [betaB0CombAtom_eq]
  congr 1
  funext i
  have h1 : betaB0Subset X (betaB0Free D i) = true ↔
      X.toFinset ⊆ betaModelRows \ D.spec.active i := by
    rw [betaB0Subset_eq, betaB0Free, betaB0Diff_eq, betaB0Rows_toFinset]
    rfl
  have h2 := betaB0PlusCap_eq D ε i
  simp only [h1, h2]
  rfl

theorem betaB0PlaneAtom_eq (D : BetaB0Sig) (ε : Bool) (X : List BetaModelRow) (m : ℕ) :
    betaB0PlaneAtom D ε X m =
      betaLawPlaneAtom D.spec ε X.toFinset (D.plusOrder[m]?.getD 0) := by
  unfold betaB0PlaneAtom betaLawPlaneAtom
  rw [betaB0CombAtom_eq]
  congr 1
  funext i
  have h1 : betaB0Subset X (D.active i) = true ↔ X.toFinset ⊆ D.spec.active i := by
    rw [betaB0Subset_eq]
    rfl
  have h2 := betaB0PlusCap_eq D ε i
  simp only [h1, h2]
  rfl

/-! ### The B0 index and its atoms -/

/-- The index kinds B0 uses. Lines and planes carry the plus position `m` of their pivot. -/
inductive BetaB0Idx
  | full
  | f2 (X : List BetaModelRow) (i : Fin 4) (m : Bool)
  | line (ε : Bool) (X : List BetaModelRow) (m : ℕ)
  | plane (ε : Bool) (X : List BetaModelRow) (m : ℕ)

/-- The kernel-form atom of a B0 index. -/
def betaB0Atom (D : BetaB0Sig) : BetaB0Idx → BetaEulerAtom
  | .full => betaB0FullAtom D
  | .f2 X i m => betaB0F2Atom D X i m
  | .line ε X m => betaB0LineAtom D ε X m
  | .plane ε X m => betaB0PlaneAtom D ε X m

/-- The reference index of the law. A line (plane) at position `m` has pivot `σ[m]` and
`J = σ.drop m` (`σ.take (m+1)`). -/
def BetaB0Idx.toIdx (σ : List (Fin 3)) : BetaB0Idx → BetaAtomIdx
  | .full => .full
  | .f2 X i m => .f2 X.toFinset i m
  | .line ε X m => .line ε X.toFinset (σ.drop m).toFinset (σ[m]?.getD 0)
  | .plane ε X m => .plane ε X.toFinset (σ.take (m + 1)).toFinset (σ[m]?.getD 0)

theorem betaB0Atom_eq (D : BetaB0Sig) (a : BetaB0Idx) :
    betaB0Atom D a = betaIdxAtom D.spec (a.toIdx D.plusOrder) := by
  cases a with
  | full => exact betaB0RowAtom_eq D 0 (fun _ => 0) (fun _ => 0) 0
  | f2 X i m =>
    exact betaB0F2Atom_eq D X i m
  | line ε X m => exact betaB0LineAtom_eq D ε X m
  | plane ε X m => exact betaB0PlaneAtom_eq D ε X m

end

end CatalanCore.Uniform.Content.Generic.UR
