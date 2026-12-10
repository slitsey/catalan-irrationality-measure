module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Family

/-! # Beta B0: the real model and the interface of the domination proof

The real model of the B0 theorem (paper B0-CORRECTED-THEOREM §4.5):

* `valR`: the value `c + Σ w_i I_i + Σ v_j e_j` of a Euler atom at real lengths `I` and bounds `e`;
* `maxR f l`: the maximum of `0` and the values over a list (the template's `0`-floored max);
* `BetaFeas d π σ I e`: the design-independent polytope of a type `(d, π, σ)` (a consequence of the
  floor identities; derived from the seven forms by `BetaB0Feas`, never assumed in a design);
* `BetaB0Dom a`: the atom of the index `a` is at most the B0 maximum at every feasible point where
  `a` is admitted;
* the six domination statements (`BetaB0DomF2`, …) that modules 6–11 prove and `BetaB0Main` consumes.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- The real value of a Euler atom at lengths `I` and bounds `e`. -/
def BetaEulerAtom.valR (A : BetaEulerAtom) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) : ℝ :=
  (A.constant : ℝ) + (∑ i, (A.lengthWeight i : ℝ) * I i) + ∑ j, (A.boundWeight j : ℝ) * e j

/-- The `0`-floored maximum over a list. -/
def maxR {α : Type} (f : α → ℝ) (l : List α) : ℝ := l.foldr (fun a acc => max (f a) acc) 0

theorem maxR_nonneg {α : Type} (f : α → ℝ) (l : List α) : 0 ≤ maxR f l := by
  induction l with
  | nil => simp [maxR]
  | cons a l ih => simp only [maxR, List.foldr_cons] at ih ⊢; exact le_max_of_le_right ih

theorem le_maxR {α : Type} (f : α → ℝ) {l : List α} {a : α} (h : a ∈ l) : f a ≤ maxR f l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    simp only [maxR, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem maxR_le {α : Type} (f : α → ℝ) {l : List α} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a ∈ l, f a ≤ B) : maxR f l ≤ B := by
  induction l with
  | nil => simpa [maxR] using hB
  | cons b l ih =>
    simp only [maxR, List.foldr_cons]
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The feasible polytope of a type `(d, π, σ)`: `I` the five lengths (in units of the prime), `e`
the three plus bounds (labels `0,1,2`) and the minus bound (label `3`).

* `I` is a probability vector;
* the minus bound is `1/2`; label `0` is `T₄ ∈ [0,1)`; labels `1,2` differ by exactly `1/2`
  (`1 - T₆`, `1 - T₅` with `T₆ = frac (T₅ + 1/2)`);
* `σ` sorts the plus bounds (ties by label);
* the mean of `c_i = d - |A_i|` is `7/2 - (u+v+w)` (the floor identity for the dimension). -/
structure BetaFeas (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ)
    (e : Fin 4 → ℝ) : Prop where
  dim : 2 ≤ d ∧ d ≤ 8
  cut : π ∈ betaCutOrders
  plus : σ ∈ betaPlusOrders
  I_nonneg : ∀ i, 0 ≤ I i
  I_sum : ∑ i, I i = 1
  e_minus : e 3 = 1 / 2
  e_zero : 0 ≤ e 0 ∧ e 0 < 1
  e_pair : (e 2 = e 1 + 1 / 2 ∧ 0 < e 1 ∧ e 1 ≤ 1 / 2) ∨
    (e 1 = e 2 + 1 / 2 ∧ 0 < e 2 ∧ e 2 ≤ 1 / 2)
  sorted : σ.Pairwise fun a b => e a.castSucc < e b.castSucc ∨ (e a.castSucc = e b.castSucc ∧ a ≤ b)
  mean : ∑ i, I i * ((d : ℝ) - ((betaActiveAfter π i).card : ℝ)) = 7 / 2 - (e 0 + e 1 + e 2)

/-- The signature of the type `(d, π, σ)` in the law's (Finset) form. -/
def betaSig (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) : BetaAtomSignature :=
  ⟨d, betaActiveAfter π, σ⟩

/-- The real value of the atom of the index `a` at the type `(d, π, σ)`. -/
def betaIdxValR (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (a : BetaAtomIdx)
    (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) : ℝ :=
  (betaIdxAtom (betaSig d π σ) a).valR I e

/-- The maximum over the law's whole family. -/
def betaFullMax (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) : ℝ :=
  maxR (fun a => betaIdxValR d π σ a I e) (betaFamilyIdx (betaSig d π σ))

/-- The maximum over the B0 retained family. -/
def betaB0Max (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) : ℝ :=
  maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) (betaB0Idx (betaB0Sig d π σ))

/-- The kernel-form atom has the real value of the reference atom. -/
theorem betaB0Atom_valR (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (b : BetaB0Idx)
    (I : Fin 5 → ℝ) (e : Fin 4 → ℝ) :
    (betaB0Atom (betaB0Sig d π σ) b).valR I e = betaIdxValR d π σ (b.toIdx σ) I e := by
  unfold betaIdxValR betaSig
  rw [betaB0Atom_eq, betaB0Sig_spec]
  rfl

/-- `a` is dominated by the B0 maximum at every feasible point of every type at which it is admitted. -/
def BetaB0Dom (a : BetaAtomIdx) : Prop :=
  ∀ (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ),
    BetaFeas d π σ I e → betaAdmit (betaSig d π σ) a →
      betaIdxValR d π σ a I e ≤ betaB0Max d π σ I e

/-- Domination of the pure `f2` rows (BB-pure, BB-Kform, BB-chain; the `BP2` atoms included). -/
def BetaB0DomF2 : Prop := ∀ (X : Finset BetaModelRow) (i : Fin 4) (m : Bool), BetaB0Dom (.f2 X i m)

/-- Domination of the forced `f1` rows (BB-pure, BB-chain; the `BP3` atoms included). -/
def BetaB0DomF1 : Prop :=
  ∀ (X : Finset BetaModelRow) (i : Fin 4) (m : Bool) (r : ℕ), BetaB0Dom (.f1 X i m r)

/-- Domination of the combined full atoms (BB-62). -/
def BetaB0DomCombFull : Prop := ∀ ε : Bool, BetaB0Dom (.combFull ε)

/-- Domination of the combined minus atom (BB-62). -/
def BetaB0DomCombMinus : Prop := BetaB0Dom .combMinus

/-- Domination of the combined lines (BB-comb). -/
def BetaB0DomLine : Prop :=
  ∀ (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3), BetaB0Dom (.line ε X J j)

/-- Domination of the combined planes (BB-comb). -/
def BetaB0DomPlane : Prop :=
  ∀ (ε : Bool) (X : Finset BetaModelRow) (J : Finset (Fin 3)) (j : Fin 3), BetaB0Dom (.plane ε X J j)

end

end CatalanCore.Uniform.Content.Generic.UR
