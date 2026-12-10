module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Template
public import CatalanCore.Uniform.Content.Generic.UR.BetaLHeadValid

/-! # Beta lookup head, BH2: semantic selection of the type tree from a guard table

On a window where every guard of the type tree is constant (as read from a table of guard runs),
the continuous value of `betaTypeTree` is the continuous value of the leaf of the selected type.
This is the semantic counterpart of part A's `betaTypeTree_const` (which is about `compileAtI`
on a window where the guard runs are one run); it lets the split route select the leaf per piece
of a window whose guards are NOT one run.  Everything here is about `GExpr.contAt`; no kernel
evaluation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.BetaLHead

open CatalanCore.Uniform.Content.Generic.UR CatalanCore.Uniform.Content.Generic.UR.GuardedDensity
  CatalanCore.Uniform.Content.Generic.UR.IntEval
open CatalanCore.Uniform.Content.Generic.HOL

/-! ### Index form of `List.find?` -/

/-- Position of the first element satisfying `p`. -/
def firstIdx {α : Type} (p : α → Bool) : List α → Option ℕ
  | [] => none
  | a :: as => if p a then some 0 else (firstIdx p as).map (· + 1)

theorem firstIdx_lt {α : Type} (p : α → Bool) : ∀ (L : List α) (i : ℕ), firstIdx p L = some i →
    i < L.length
  | [], i, h => by simp [firstIdx] at h
  | a :: as, i, h => by
    simp only [firstIdx] at h
    by_cases hp : p a = true
    · simp [hp] at h; subst h; simp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : firstIdx p as with
      | none => simp [hr] at h
      | some j =>
        simp [hr] at h; subst h
        have := firstIdx_lt p as j hr
        simp; omega

/-- The Boolean value of a chain `f a₀ a₁ ∧ f a₁ a₂ ∧ … ∧ tru`. -/
def chainFlag {α : Type} (f : α → α → Bool) (tru : Bool) : List α → Bool
  | a :: b :: rest => f a b && chainFlag f tru (b :: rest)
  | _ => tru

/-- The continuous value of a `betaSelect` with constant guards. -/
theorem betaSelect_cont {α : Type} (g : α → Guard) (f : α → GExpr) (b : α → Bool) (env : List ℤ)
    (x : ℝ) (d0 : α) :
    ∀ (L : List α), (∀ y ∈ L, (g y).cont env x ↔ b y = true) →
      (betaSelect g f L).contAt env x =
        match firstIdx b L with
        | some i => (f (L.getD i d0)).contAt env x
        | none => 0
  | [], _ => by
    simp [betaSelect, firstIdx, betaZeroE, GExpr.contAt, Coeff.eval]
  | y :: ys, hg => by
    classical
    have hy := hg y List.mem_cons_self
    have ih := betaSelect_cont g f b env x d0 ys (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    simp only [betaSelect, GExpr.contAt, firstIdx]
    by_cases hb : b y = true
    · have hgc : (g y).cont env x := hy.mpr hb
      simp [hgc, hb]
    · have hgc : ¬ (g y).cont env x := fun h => hb (hy.mp h)
      simp only [hgc, hb, ↓reduceIte, Bool.false_eq_true]
      rw [ih]
      cases hr : firstIdx b ys <;> simp

/-- The guard of a chain is true iff every consecutive comparison is. -/
theorem betaChain_cont {α : Type} (g : α → α → Guard) (f : α → α → Bool) (tru : Bool)
    (env : List ℤ) (x : ℝ) (htrue : betaTrueGuard.cont env x ↔ tru = true) :
    ∀ (L : List α), (∀ a b, (∃ pre post, L = pre ++ a :: b :: post) → ((g a b).cont env x ↔ f a b = true)) →
      ((betaChainGuard g L).cont env x ↔
        (chainFlag f tru L) = true)
  | [], _ => by simpa [betaChainGuard, chainFlag] using htrue
  | [a], _ => by simpa [betaChainGuard, chainFlag] using htrue
  | a :: b :: rest, h => by
    simp only [betaChainGuard, chainFlag, GExpr.contAt, Guard.cont, Bool.and_eq_true]
    have h1 := h a b ⟨[], rest, rfl⟩
    have ih := betaChain_cont g f tru env x htrue (b :: rest) (by
      intro a' b' ⟨pre, post, hp⟩
      exact h a' b' ⟨a :: pre, post, by simp [hp]⟩)
    rw [h1, ih]

/-- The continuous value of the type tree with constant guards: the leaf of the selected type. -/
theorem betaTypeTree_cont (S : BetaScheme)
    (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr) (env : List ℤ) (x : ℝ)
    (bd : ℕ → Bool) (bc : List (Fin 4) → Bool) (bp : List (Fin 3) → Bool)
    (hd : ∀ d ∈ betaDims, (betaDimGuard S d).cont env x ↔ bd d = true)
    (hc : ∀ π ∈ betaCutOrders, (betaCutGuard S π).cont env x ↔ bc π = true)
    (hp : ∀ σ ∈ betaPlusOrders, (betaPlusGuard S σ).cont env x ↔ bp σ = true) :
    (betaTypeTree S leaf).contAt env x =
      match firstIdx bd betaDims, firstIdx bc betaCutOrders, firstIdx bp betaPlusOrders with
      | some i, some j, some k =>
          (leaf (betaDims.getD i 0) (betaCutOrders.getD j []) (betaPlusOrders.getD k [])).contAt env x
      | _, _, _ => 0 := by
  unfold betaTypeTree
  rw [betaSelect_cont _ _ bd env x 0 betaDims hd]
  rcases hi : firstIdx bd betaDims with _ | i
  · simp
  · simp only
    rw [betaSelect_cont _ _ bc env x [] betaCutOrders hc]
    rcases hj : firstIdx bc betaCutOrders with _ | j
    · simp
    · simp only
      rw [betaSelect_cont _ _ bp env x [] betaPlusOrders hp]
      rcases hk : firstIdx bp betaPlusOrders with _ | k <;> simp

end CatalanCore.Uniform.Content.Generic.UR.BetaLHead
