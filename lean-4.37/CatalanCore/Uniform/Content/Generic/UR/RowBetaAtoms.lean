module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFibre

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanCore.Uniform.Content.Generic.HOL

/-- A constant-subspace Euler candidate is affine in the five
interval lengths and four degree bounds. -/
structure BetaEulerAtom where
  constant : ℤ
  lengthWeight : Fin 5 → ℤ
  boundWeight : Fin 4 → ℤ

def BetaEulerAtom.value (A : BetaEulerAtom) (I : Fin 5 → ℚ) (e : Fin 4 → ℚ) : ℚ :=
  A.constant + (∑ i, (A.lengthWeight i : ℚ) * I i) + ∑ j, (A.boundWeight j : ℚ) * e j

/-- The discrete data shared by the candidates of one signature piece. -/
structure BetaAtomSignature where
  dimension : ℕ
  active : Fin 5 → Finset BetaModelRow
  plusOrder : List (Fin 3)

def betaModelRows : Finset BetaModelRow := {.a, .l₁, .l₂, .b, .h₁, .h₂}

def betaRowSubsets : List (Finset BetaModelRow) :=
  ([.a, .l₁, .l₂, .b, .h₁, .h₂] : List BetaModelRow).sublists.map List.toFinset

def betaPlusOrder (e : Fin 4 → ℚ) : List (Fin 3) :=
  ([0, 1, 2] : List (Fin 3)).mergeSort fun i j =>
    decide (e i.castSucc < e j.castSucc ∨ (e i.castSucc = e j.castSucc ∧ i ≤ j))

def betaAtomSignature (S : BetaScheme) (y : ℚ) : BetaAtomSignature :=
  ⟨(betaChiZero S y + 3).toNat, betaActiveAfter (betaCutOrder S y),
    betaPlusOrder (betaCovectorBounds S y)⟩

def betaCombPointwise (D : BetaAtomSignature) (i : Fin 5) : ℕ :=
  D.dimension - ((D.active i).card + 4)

def betaCombAtom (D : BetaAtomSignature) (ε dimU : ℕ) (cap : Fin 5 → ℕ)
    (bounds : Fin 4 → ℤ) : BetaEulerAtom :=
  ⟨0, fun i =>
    (betaCombPointwise D i : ℤ) + cap i + (if (D.active i).card + 4 ≤ D.dimension then ε else 0) -
      (dimU + ε : ℕ), fun j => bounds j + (if j = 3 then (ε : ℤ) else 0)⟩

/-- GC10, including the full and minus-only spaces, and the lines
and planes whose incidence is forced by the label subsets. -/
def betaCombAtoms (D : BetaAtomSignature) : List BetaEulerAtom :=
  ([0, 1] : List ℕ).flatMap fun (ε : ℕ) =>
    let d' := (D.dimension : ℤ) - 1 + (ε : ℤ)
    let gap := 9 - d'
    let g := fun k : ℕ => ((k : ℤ) - gap).toNat
    let h := fun k : ℕ => ((k : ℤ) - d').toNat
    let free := fun i => betaModelRows \ D.active i
    let s := fun i => g (3 + (free i).card) - g (free i).card
    let plus := fun j : Fin 4 => if j.val < 3 then (1 : ℤ) else 0
    let full := betaCombAtom D ε 3 s plus
    let minus := if ε = 1 then [betaCombAtom D ε 0 (fun _ => 0) (fun _ => 0)] else []
    let subsets := ([0, 1, 2] : List (Fin 3)).sublists.filterMap fun l =>
      if l.isEmpty then none else some l.toFinset
    let others := subsets.flatMap fun J =>
      let lo := (D.plusOrder.find? (· ∈ J)).getD 0
      let hi := (D.plusOrder.reverse.find? (· ∈ J)).getD 0
      betaRowSubsets.flatMap fun X =>
        let n := X.card
        let k := J.card
        let line := if g n < g (k + n) then
          [betaCombAtom D ε 1 (fun i => if X ⊆ free i ∨ s i = 3 then 1 else 0)
            (fun j => if j = lo.castSucc then 1 else 0)] else []
        let plane := if h n < h (k + n) then
          [betaCombAtom D ε 2 (fun i => if X ⊆ D.active i ∨ s i = 0 then s i else s i - 1)
            (fun j => plus j - if j = hi.castSucc then 1 else 0)] else []
        line ++ plane
    full :: minus ++ others

abbrev BetaFunctional := BetaModelRow ⊕ Fin 4

def betaRowLabels (X : Finset BetaModelRow) : Finset BetaFunctional := X.image Sum.inl

def betaAtomCovector (j : Fin 3) : BetaFunctional := Sum.inr j.castSucc

def betaMinusLabel : BetaFunctional := Sum.inr 3

def betaCovectorPrefix (D : BetaAtomSignature) (i : ℕ) : Finset BetaFunctional :=
  ((D.plusOrder.take i).map betaAtomCovector).toFinset

def betaUniformRank (D : BetaAtomSignature) (X : Finset BetaFunctional) : ℕ :=
  min X.card D.dimension

def betaFlatMeet (D : BetaAtomSignature) (X Y : Finset BetaFunctional) : ℕ :=
  betaUniformRank D X + betaUniformRank D Y - betaUniformRank D (X ∪ Y)

def betaRowAtom (D : BetaAtomSignature) (r : ℕ) (capA : Fin 5 → ℕ)
    (capL : Fin 3 → ℕ) (capM : ℕ) : BetaEulerAtom :=
  let dL := fun i : Fin 3 =>
    (capL i : ℤ) - (if i.val = 0 then 0 else capL (Fin.ofNat 3 (i.val - 1)) : ℕ)
  ⟨-4 - (r : ℤ) + (∑ i : Fin 3, dL i) + (capM : ℤ),
    fun i => ((D.dimension - (D.active i).card : ℕ) : ℤ) + (capA i : ℤ),
    fun j => 1 - (∑ i : Fin 3, if (D.plusOrder[i.val]?.getD 0).castSucc = j then dL i else 0) -
      (if j = 3 then (capM : ℤ) else 0)⟩

/-- GC4, including exact flat meets and forced intersections of a
subspace of a pair of flats. -/
def betaRowAtoms (D : BetaAtomSignature) : List BetaEulerAtom :=
  let full := betaRowAtom D 0 (fun _ => 0) (fun _ => 0) 0
  if D.dimension < 4 then [full] else
  let Ys := (List.range 4).flatMap fun i =>
    let U := betaCovectorPrefix D i
    [U, insert betaMinusLabel U]
  full :: betaRowSubsets.flatMap fun X =>
    let rows := betaRowLabels X
    Ys.flatMap fun Y =>
      let U := rows ∪ Y
      let th := betaUniformRank D U
      let F₂ := if 0 < th ∧ th < D.dimension then
        [betaRowAtom D th (fun i => betaFlatMeet D U (betaRowLabels (D.active i)))
          (fun j => betaFlatMeet D U (betaCovectorPrefix D (j.val + 1)))
          (betaFlatMeet D U {betaMinusLabel})] else []
      let s := betaFlatMeet D rows Y
      let capA := fun i =>
        min s (betaFlatMeet D rows (betaRowLabels (D.active i)) + betaUniformRank D Y - D.dimension)
      let capL := fun j : Fin 3 => betaFlatMeet D rows (Y ∩ betaCovectorPrefix D (j.val + 1))
      let capM := if betaMinusLabel ∈ Y then betaFlatMeet D rows {betaMinusLabel} else 0
      let F₁ := (List.range s).map fun r =>
        let forced := fun cap : ℕ => r + 1 + cap - s
        betaRowAtom D (r + 1) (forced ∘ capA) (forced ∘ capL) (forced capM)
      F₂ ++ F₁

def betaEulerAtoms (D : BetaAtomSignature) : List BetaEulerAtom :=
  betaRowAtoms D ++ betaCombAtoms D

/-- Type-(c) combines zero and all the Euler-characteristic bounds. -/
def betaEulerMaximum (S : BetaScheme) (y : ℚ) : ℚ :=
  let I := fun i => (betaFibreData S y i).length
  let e := betaCovectorBounds S y
  (betaEulerAtoms (betaAtomSignature S y)).foldl (fun best A => max best (A.value I e)) 0

def betaCorankDensity (S : BetaScheme) (x : ℚ) : ℚ :=
  x * betaEulerMaximum S x⁻¹

end CatalanCore.Uniform.Content.Generic.UR
