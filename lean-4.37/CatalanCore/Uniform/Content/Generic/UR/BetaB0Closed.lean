module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Unfold

/-! # Beta B0: the paper's closed forms and the Id statements (module 11 targets)

`betaCR` is `c_i = d - |A_i|` (an integer, possibly negative); `betaK r = E[(r - c)_+]` (paper `K_r`);
`betaEs m` the `m`th sorted plus bound (`u, v, w` for `m = 0, 1, 2`).  The `R`, `F`, `D` forms are
the paper's rows on the cheapest covectors and the fibre forms.  The `BetaB0Id*` propositions are the
statements module 11 proves: the value of each retained representative, in the law's atom
definitions, equals its closed form at every feasible point.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

/-- `c_i = d - |A_i|`. -/
def betaCR (d : ℕ) (π : List (Fin 4)) (k : Fin 5) : ℝ := (d : ℝ) - ((betaActiveAfter π k).card : ℝ)

/-- `K_r = E[(r - c)_+]`. -/
def betaK (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) (r : ℕ) : ℝ :=
  ∑ k, I k * max ((r : ℝ) - betaCR d π k) 0

/-- The `m`th sorted plus bound (`u, v, w` for `m = 0, 1, 2`). -/
def betaEs (σ : List (Fin 3)) (e : Fin 4 → ℝ) (m : ℕ) : ℝ := betaEσ σ e m

/-- `E[[P]]`-sums over fibres with a predicate on the active set. -/
def betaFibreMass (π : List (Fin 4)) (I : Fin 5 → ℝ) (P : Finset BetaModelRow → Prop)
    [DecidablePred P] : ℝ :=
  ∑ k, if P (betaActiveAfter π k) then I k else 0

/-- `R_0 = K_0` (the full row). -/
def betaR0 (d : ℕ) (π : List (Fin 4)) (I : Fin 5 → ℝ) : ℝ := betaK d π I 0

/-- `F_A(X) = K_1 - v + E[A_i = X]`, `|X| = d-1`. -/
def betaFA (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (X : Finset BetaModelRow) : ℝ :=
  betaK d π I 1 - betaEs σ e 1 + betaFibreMass π I (fun A => A = X)

/-- `F_B` in witness form: `X` the free witness (`|X| = 7-d`): `K_2 - v - w + E[X ⊆ free_i, 1 ≤ c_i ≤ 2]`. -/
def betaFB (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (X : Finset BetaModelRow) : ℝ :=
  betaK d π I 2 - betaEs σ e 1 - betaEs σ e 2 +
    ∑ k, if X ⊆ betaModelRows \ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2
      then I k else 0

/-- `F_C(X) = K_1 - w + E[X ⊆ A_i, 1 ≤ c_i ≤ 2]`, `|X| = d-2`. -/
def betaFC (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (X : Finset BetaModelRow) : ℝ :=
  betaK d π I 1 - betaEs σ e 2 +
    ∑ k, if X ⊆ betaActiveAfter π k ∧ 1 ≤ betaCR d π k ∧ betaCR d π k ≤ 2 then I k else 0

/-- `D_P(X) = K_2 - 1/2 - v + E[A_i = X]`, `|X| = d-2`. -/
def betaDP (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (X : Finset BetaModelRow) : ℝ :=
  betaK d π I 2 - 1 / 2 - betaEs σ e 1 + betaFibreMass π I (fun A => A = X)

/-- `D_L(X) = K_2 - u - w + E[A_i = X]`, `|X| = d-2`. -/
def betaDL (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (X : Finset BetaModelRow) : ℝ :=
  betaK d π I 2 - betaEs σ e 0 - betaEs σ e 2 + betaFibreMass π I (fun A => A = X)

/-- Feasible point, shorthand. -/
abbrev BF := BetaFeas

/-- ID, full row: `R_0`. -/
def BetaB0IdFull : Prop :=
  ∀ d π σ I e, BF d π σ I e → betaIdxValR d π σ .full I e = betaR0 d π I

/-- ID, pure covector rows (`d ≥ 4`): `f2 ∅ (p, m')` has value
`K_{p+m'} - Σ_{i<p} (sorted plus bound i) - m'/2`.  `R_1, R_2a, R_2b, R_3, R_4` are
`(p,m') = (1,0),(2,0),(1,1),(2,1),(3,1)`. -/
def BetaB0IdPure : Prop :=
  ∀ d π σ I e, BF d π σ I e → 4 ≤ d → ∀ (p : Fin 4) (m' : Bool),
    betaIdxValR d π σ (.f2 ∅ p m') I e =
      betaK d π I (p.val + (if m' then 1 else 0)) -
        (∑ i ∈ Finset.range p.val, betaEs σ e i) - (if m' then 1 / 2 else 0)

/-- ID, `F_A`: the plane `ε = 1`, pivot position 1, `|X| = d - 1`. -/
def BetaB0IdFA : Prop :=
  ∀ d π σ I e, BF d π σ I e → ∀ X : Finset BetaModelRow, X.card + 1 = d →
    betaIdxValR d π σ (.plane true X (σ.take 2).toFinset (σ[1]?.getD 0)) I e = betaFA d π σ I e X

/-- ID, `F_B`: the line `ε = 1`, pivot position 0 (`J` all), free witness `|X| = 7 - d`. -/
def BetaB0IdFB : Prop :=
  ∀ d π σ I e, BF d π σ I e → ∀ X : Finset BetaModelRow, X.card + d = 7 →
    betaIdxValR d π σ (.line true X σ.toFinset (σ[0]?.getD 0)) I e = betaFB d π σ I e X

/-- ID, `F_C`: the plane `ε = 1`, pivot position 2 (`J` all), `|X| = d - 2`. -/
def BetaB0IdFC : Prop :=
  ∀ d π σ I e, BF d π σ I e → ∀ X : Finset BetaModelRow, X.card + 2 = d →
    betaIdxValR d π σ (.plane true X σ.toFinset (σ[2]?.getD 0)) I e = betaFC d π σ I e X

/-- ID, `D_P`: the plane `ε = 0`, pivot position 1, `|X| = d - 2`. -/
def BetaB0IdDP : Prop :=
  ∀ d π σ I e, BF d π σ I e → ∀ X : Finset BetaModelRow, X.card + 2 = d →
    betaIdxValR d π σ (.plane false X (σ.take 2).toFinset (σ[1]?.getD 0)) I e = betaDP d π σ I e X

/-- ID, `D_L`: the line `ε = 1`, pivot position 1, free witness `|X| = 8 - d`; `X = rows \ A_i`. -/
def BetaB0IdDL : Prop :=
  ∀ d π σ I e, BF d π σ I e → ∀ X : Finset BetaModelRow, X.card + d = 8 →
    betaIdxValR d π σ (.line true X (σ.drop 1).toFinset (σ[1]?.getD 0)) I e =
      betaDL d π σ I e (betaModelRows \ X)

end

end CatalanCore.Uniform.Content.Generic.UR
