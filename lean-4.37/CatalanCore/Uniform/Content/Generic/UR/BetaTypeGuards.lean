module

public import CatalanCore.Uniform.Content.Generic.UR.BetaForms

/-! # Beta template: type guards over all 1008 `(d, π, σ)` (BT-ord)

Design §2.2.  The dimension guard, the 24 cut-order guards and the 6 plus-order guards are fixed,
design-independent literal lists of comparison guards on the seven residues.  A comparison guard
is an affine guard in the floor indices; it holds exactly when the integers `p·u + ε·(a_κ mod p)`
compare.  The guards select exactly the canonical type (`betaTypeTree_disc`).  No sort, no
`find?`, no generated list: the case split is a function of the type and its guards only.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- A signed residue `p·u + ε·(a_κ mod p)`. -/
structure BetaSC where
  u : ℤ
  ε : ℤ
  κ : Fin 7

def BetaSC.val (P : Parameters) (p : ℕ) (c : BetaSC) : ℤ :=
  (p : ℤ) * c.u + c.ε * ((betaNum P p c.κ % p : ℕ) : ℤ)

/-- Cut `j` is the residue of the `j`th number. -/
def betaCutSC (j : Fin 4) : BetaSC := ⟨0, 1, Fin.castLE (by norm_num) j⟩

/-- Plus bound `j`: `b₀ = q mod p`, `b₁ = p - (h+m) mod p`, `b₂ = p - h mod p`. -/
def betaPlusSC : Fin 3 → BetaSC := ![⟨0, 1, 4⟩, ⟨1, -1, 6⟩, ⟨1, -1, 5⟩]

/-- Twice the intercept of the `κ`th form. -/
def betaIcpt2 : Fin 7 → ℤ := ![0, 0, 0, 0, 0, 0, 1]

theorem betaIcpt_eq (κ : Fin 7) : (betaIcpt κ : ℚ) = (betaIcpt2 κ : ℚ) / 2 := by
  fin_cases κ <;> simp [betaIcpt, betaIcpt2]

/-- The affine form of the comparison guard of two signed residues: `(val y - val x) / p`, in the
floor indices (env index of `k_κ` is `6 - κ`). -/
def betaCmpAff (S : BetaScheme) (x y : BetaSC) : Affine :=
  ⟨.reciprocal,
    ⟨1 / 2, .add (.constant (2 * (y.u - x.u) + y.ε * betaIcpt2 y.κ - x.ε * betaIcpt2 x.κ))
      (.add (.mul (.constant (-2 * y.ε)) (.index (6 - y.κ.val)))
        (.mul (.constant (2 * x.ε)) (.index (6 - x.κ.val))))⟩,
    ⟨(y.ε : ℚ) * betaSlope S y.κ - x.ε * betaSlope S x.κ, .constant 1⟩,
    ⟨(y.ε : ℚ) * betaOff y.κ - x.ε * betaOff x.κ, .constant 1⟩⟩

/-- The comparison guard `x ≤ y` (`strict`: `x < y`). -/
def betaCmp (S : BetaScheme) (x y : BetaSC) (strict : Bool) : Guard :=
  .affine (betaCmpAff S x y) strict

/-- The always-true guard. -/
def betaTrueGuard : Guard := .affine ⟨.physical, ⟨0, .constant 1⟩, ⟨0, .constant 1⟩, ⟨0, .constant 1⟩⟩ false

/-- The zero expression. -/
def betaZeroE : GExpr := .affine ⟨0, .constant 1⟩ ⟨0, .constant 1⟩

/-- The guard of a consecutive chain `g a₀ a₁ ∧ g a₁ a₂ ∧ …`. -/
def betaChainGuard {α : Type} (g : α → α → Guard) : List α → Guard
  | a :: b :: rest => .and (g a b) (betaChainGuard g (b :: rest))
  | _ => betaTrueGuard

/-- The type tree: nested `choose` over a list; the first satisfied guard wins. -/
def betaSelect {α : Type} (g : α → Guard) (f : α → GExpr) : List α → GExpr
  | [] => betaZeroE
  | x :: xs => .choose (g x) (f x) (betaSelect g f xs)

def betaCutOrders : List (List (Fin 4)) :=
  [[0,1,2,3],
   [0,1,3,2],
   [0,2,1,3],
   [0,2,3,1],
   [0,3,1,2],
   [0,3,2,1],
   [1,0,2,3],
   [1,0,3,2],
   [1,2,0,3],
   [1,2,3,0],
   [1,3,0,2],
   [1,3,2,0],
   [2,0,1,3],
   [2,0,3,1],
   [2,1,0,3],
   [2,1,3,0],
   [2,3,0,1],
   [2,3,1,0],
   [3,0,1,2],
   [3,0,2,1],
   [3,1,0,2],
   [3,1,2,0],
   [3,2,0,1],
   [3,2,1,0]]

def betaPlusOrders : List (List (Fin 3)) :=
  [[0,1,2],
   [0,2,1],
   [1,0,2],
   [1,2,0],
   [2,0,1],
   [2,1,0]]

def betaDims : List ℕ := [2, 3, 4, 5, 6, 7, 8]

def betaCutGuard (S : BetaScheme) (π : List (Fin 4)) : Guard :=
  betaChainGuard (fun a b => betaCmp S (betaCutSC a) (betaCutSC b) (decide (¬ a ≤ b))) π

def betaPlusGuard (S : BetaScheme) (σ : List (Fin 3)) : Guard :=
  betaChainGuard (fun a b => betaCmp S (betaPlusSC a) (betaPlusSC b) (decide (¬ a ≤ b))) σ

def betaDimGuard (S : BetaScheme) (d : ℕ) : Guard :=
  .and (.integer (.coefficient (.constant (d : ℤ))) (betaDimI S) false)
    (.integer (betaDimI S) (.coefficient (.constant (d : ℤ))) false)

/-- The type tree over all `(d, π, σ)`: the leaf of the canonical type, zero if none. -/
def betaTypeTree (S : BetaScheme) (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr) : GExpr :=
  betaSelect (betaDimGuard S) (fun d =>
    betaSelect (betaCutGuard S) (fun π =>
      betaSelect (betaPlusGuard S) (fun σ => leaf d π σ) betaPlusOrders) betaCutOrders) betaDims

/-! ### Selection -/

theorem betaSelect_disc {α : Type} (g : α → Guard) (f : α → GExpr) (env : List ℤ) (n p : ℕ)
    (L : List α) (x : α) (hx : x ∈ L) (hg : (g x).disc env n p)
    (hu : ∀ y ∈ L, (g y).disc env n p → y = x) :
    (betaSelect g f L).discAt env n p = (f x).discAt env n p := by
  induction L with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons a l ih =>
    by_cases ha : (g a).disc env n p
    · have hax : a = x := hu a (List.mem_cons_self) ha
      subst hax
      simp only [betaSelect, GExpr.discAt, if_pos ha]
    · have hxl : x ∈ l := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd (h ▸ hg) ha
        · exact h
      simp only [betaSelect, GExpr.discAt, if_neg ha]
      exact ih hxl (fun y hy => hu y (List.mem_cons_of_mem _ hy))

/-- A chain of consecutive relations. -/
def chainHolds {α : Type} (r : α → α → Prop) : List α → Prop
  | a :: b :: rest => r a b ∧ chainHolds r (b :: rest)
  | _ => True

theorem chainHolds_iff_pairwise {α : Type} (r : α → α → Prop)
    (ht : ∀ a b c, r a b → r b c → r a c) (l : List α) : chainHolds r l ↔ l.Pairwise r := by
  induction l with
  | nil => simp [chainHolds]
  | cons a l ih =>
    cases l with
    | nil => simp [chainHolds]
    | cons b rest =>
      rw [List.pairwise_cons, ← ih]
      constructor
      · rintro ⟨hab, hch⟩
        refine ⟨?_, hch⟩
        have hp := (ih.mp hch)
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · exact ht _ _ _ hab ((List.pairwise_cons.mp hp).1 x hx)
      · rintro ⟨h, hch⟩
        exact ⟨h b List.mem_cons_self, hch⟩

section

variable (S : BetaScheme) {n p : ℕ} (hcov : S.Covers) (hI : S.ScaleOK n) (hp : p.Prime)
  (hp2 : p ≠ 2)

include hcov hI hp hp2

theorem betaEnv_get (κ : Fin 7) :
    ((betaEnv (betaParametersAt S n) p)[6 - κ.val]?.getD 0) =
      ((betaNum (betaParametersAt S n) p κ / p : ℕ) : ℤ) := by
  fin_cases κ <;> rfl

/-- The comparison guard's affine form equals `(val y - val x) / p`. -/
theorem betaCmp_value (x y : BetaSC) :
    (betaCmpAff S x y).disc (betaEnv (betaParametersAt S n) p) n p =
      (((y.val (betaParametersAt S n) p - x.val (betaParametersAt S n) p : ℤ) : ℝ)) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx := betaForm_core S hcov hI hp hp2 x.κ
  have hy := betaForm_core S hcov hI hp hp2 y.κ
  have rx := nat_residue_real (betaNum (betaParametersAt S n) p x.κ) p hp.pos
  have ry := nat_residue_real (betaNum (betaParametersAt S n) p y.κ) p hp.pos
  have fx := nat_floor_div_real (betaNum (betaParametersAt S n) p x.κ) p hp.pos
  have fy := nat_floor_div_real (betaNum (betaParametersAt S n) p y.κ) p hp.pos
  have ix : (((betaIcpt x.κ : ℚ)) : ℝ) = (betaIcpt2 x.κ : ℝ) / 2 := by
    rw [betaIcpt_eq]; push_cast; ring
  have iy : (((betaIcpt y.κ : ℚ)) : ℝ) = (betaIcpt2 y.κ : ℝ) / 2 := by
    rw [betaIcpt_eq]; push_cast; ring
  simp only [betaCmpAff, Affine.disc, Coeff.eval, ICoeff.eval, betaEnv_get S hcov hI hp hp2]
  simp only [BetaSC.val]
  rw [ix] at hx
  rw [iy] at hy
  rw [fx] at rx
  rw [fy] at ry
  have rx' : (((betaNum (betaParametersAt S n) p x.κ % p : ℕ)) : ℝ) = p *
      ((betaIcpt2 x.κ : ℝ) / 2 + (betaSlope S x.κ : ℝ) * ((n : ℝ) / p) + (betaOff x.κ : ℝ) / p -
        ((betaNum (betaParametersAt S n) p x.κ / p : ℕ) : ℝ)) := by
    rw [hx]; simpa only [Int.cast_natCast] using rx.symm
  have ry' : (((betaNum (betaParametersAt S n) p y.κ % p : ℕ)) : ℝ) = p *
      ((betaIcpt2 y.κ : ℝ) / 2 + (betaSlope S y.κ : ℝ) * ((n : ℝ) / p) + (betaOff y.κ : ℝ) / p -
        ((betaNum (betaParametersAt S n) p y.κ / p : ℕ) : ℝ)) := by
    rw [hy]; simpa only [Int.cast_natCast] using ry.symm
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg,
    Int.cast_ofNat, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg]
  rw [rx', ry']
  field_simp
  ring


theorem betaCmp_disc (x y : BetaSC) (strict : Bool) :
    (betaCmp S x y strict).disc (betaEnv (betaParametersAt S n) p) n p ↔
      (if strict then x.val (betaParametersAt S n) p < y.val (betaParametersAt S n) p
        else x.val (betaParametersAt S n) p ≤ y.val (betaParametersAt S n) p) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold betaCmp Guard.disc
  rw [betaCmp_value S hcov hI hp hp2]
  cases strict
  · simp only [Bool.false_eq_true, if_false]
    rw [le_div_iff₀ hp']
    simp only [zero_mul]
    norm_cast
    omega
  · simp only [if_true]
    rw [lt_div_iff₀ hp']
    simp only [zero_mul]
    norm_cast
    omega

end

theorem betaTrueGuard_disc (env : List ℤ) (n p : ℕ) : betaTrueGuard.disc env n p := by
  simp [betaTrueGuard, Guard.disc, Affine.disc, Coeff.eval, ICoeff.eval]

theorem betaChain_disc {α : Type} (g : α → α → Guard) (r : α → α → Prop) (env : List ℤ)
    (n p : ℕ) (h : ∀ a b, (g a b).disc env n p ↔ r a b) :
    ∀ l : List α, (betaChainGuard g l).disc env n p ↔ chainHolds r l := by
  intro l
  induction l with
  | nil => simp [betaChainGuard, chainHolds, betaTrueGuard_disc]
  | cons a l ih =>
    cases l with
    | nil => simp [betaChainGuard, chainHolds, betaTrueGuard_disc]
    | cons b rest =>
      simp only [betaChainGuard, chainHolds, Guard.disc]
      rw [h, ih]

/-! ### The lexicographic order -/

def lexLE {m : ℕ} (K : Fin m → ℤ) (a b : Fin m) : Prop := K a < K b ∨ (K a = K b ∧ a ≤ b)

theorem lexLE_trans {m : ℕ} (K : Fin m → ℤ) (a b c : Fin m) :
    lexLE K a b → lexLE K b c → lexLE K a c := by
  unfold lexLE
  intro h1 h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

theorem lexLE_antisymm {m : ℕ} (K : Fin m → ℤ) (a b : Fin m) :
    lexLE K a b → lexLE K b a → a = b := by
  unfold lexLE
  intro h1 h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · exact absurd h2 (by omega)
  · exact absurd h1 (by omega)
  · exact le_antisymm h1' h2'

theorem lex_unique {m : ℕ} (K : Fin m → ℤ) (l c : List (Fin m)) (hlc : l.Perm c)
    (hl : l.Pairwise (lexLE K)) (hc : c.Pairwise (lexLE K)) : l = c :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => lexLE_antisymm K a b h1 h2) hl hc hlc

/-- The canonical cut order is lexicographically sorted. -/
theorem betaFiniteCutOrder_pairwise (P : Parameters) (p : ℕ) :
    (betaFiniteCutOrder P p).Pairwise (lexLE fun j => (betaFiniteCuts P p j : ℤ)) := by
  let f := betaFiniteCuts P p
  let le := fun i j : Fin 4 => decide (f i < f j ∨ (f i = f j ∧ i ≤ j))
  have ht (a b c : Fin 4) : le a b → le b c → le a c := by
    simp only [le, decide_eq_true_eq]
    omega
  have hl (a b : Fin 4) : (le a b || le b a) = true := by
    simp only [Bool.or_eq_true, le, decide_eq_true_eq]
    omega
  have h := ([0, 1, 2, 3] : List (Fin 4)).pairwise_mergeSort (le := le) ht hl
  refine h.imp ?_
  intro a b hab
  simp only [le, f, decide_eq_true_eq] at hab
  unfold lexLE
  rcases hab with hab | ⟨hab, hab'⟩
  · exact Or.inl (by beta_reduce; exact_mod_cast hab)
  · exact Or.inr ⟨by beta_reduce; exact_mod_cast hab, hab'⟩

/-- The canonical plus order is lexicographically sorted. -/
theorem betaPlusOrder_pairwise (P : Parameters) (p : ℕ) :
    (betaPlusOrder fun j => (betaFiniteBounds P p j : ℚ)).Pairwise
      (lexLE fun j : Fin 3 => (betaFiniteBounds P p j.castSucc : ℤ)) := by
  let f := fun j : Fin 3 => betaFiniteBounds P p j.castSucc
  let le := fun i j : Fin 3 => decide (f i < f j ∨ (f i = f j ∧ i ≤ j))
  have ht (a b c : Fin 3) : le a b → le b c → le a c := by
    simp only [le, decide_eq_true_eq]
    omega
  have hl (a b : Fin 3) : (le a b || le b a) = true := by
    simp only [Bool.or_eq_true, le, decide_eq_true_eq]
    omega
  have h := ([0, 1, 2] : List (Fin 3)).pairwise_mergeSort (le := le) ht hl
  have e : (betaPlusOrder fun j => (betaFiniteBounds P p j : ℚ)) =
      ([0, 1, 2] : List (Fin 3)).mergeSort le := by
    unfold betaPlusOrder
    congr 1
    funext i j
    simp only [le, f]
    apply Bool.decide_congr
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr ⟨by exact_mod_cast h, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr ⟨by exact_mod_cast h, h'⟩
  rw [e]
  refine h.imp ?_
  intro a b hab
  simp only [le, f, decide_eq_true_eq] at hab
  unfold lexLE
  rcases hab with hab | ⟨hab, hab'⟩
  · exact Or.inl (by beta_reduce; exact_mod_cast hab)
  · exact Or.inr ⟨by beta_reduce; exact_mod_cast hab, hab'⟩


theorem betaCutSC_val (P : Parameters) (p : ℕ) (j : Fin 4) :
    (betaCutSC j).val P p = (betaFiniteCuts P p j : ℤ) := by
  fin_cases j <;> simp [BetaSC.val, betaCutSC, betaNum, betaFiniteCuts]

theorem betaPlusSC_val (P : Parameters) {p : ℕ} (hp : 0 < p) (j : Fin 3) :
    (betaPlusSC j).val P p = (betaFiniteBounds P p j.castSucc : ℤ) := by
  have h5 := (Nat.mod_lt (P.h 1) hp).le
  have h6 := (Nat.mod_lt (P.h 1 + (p - 1) / 2) hp).le
  fin_cases j <;>
    simp [BetaSC.val, betaPlusSC, betaNum, betaFiniteBounds, Nat.cast_sub h5, Nat.cast_sub h6] <;>
    ring

theorem betaCutOrders_mem (π : List (Fin 4)) (h : π.Perm [0, 1, 2, 3]) : π ∈ betaCutOrders := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Perm [0, 1, 2, 3] → [a, b, c, d] ∈ betaCutOrders := by
    decide
  have hl := h.length_eq
  rcases π with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at hl
  exact key a b c d h

theorem betaPlusOrders_mem (σ : List (Fin 3)) (h : σ.Perm [0, 1, 2]) : σ ∈ betaPlusOrders := by
  have key : ∀ a b c : Fin 3, [a, b, c].Perm [0, 1, 2] → [a, b, c] ∈ betaPlusOrders := by
    decide
  have hl := h.length_eq
  rcases σ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at hl
  exact key a b c h

theorem betaCutOrders_perm : ∀ π ∈ betaCutOrders, π.Perm [0, 1, 2, 3] := by decide

theorem betaPlusOrders_perm : ∀ σ ∈ betaPlusOrders, σ.Perm [0, 1, 2] := by decide

section

variable (S : BetaScheme) {n p : ℕ} (hcov : S.Covers) (hI : S.ScaleOK n) (hp : p.Prime)
  (hp2 : p ≠ 2)

include hcov hI hp hp2

theorem betaCutGuard_iff (π : List (Fin 4)) (hπ : π.Perm [0, 1, 2, 3]) :
    (betaCutGuard S π).disc (betaEnv (betaParametersAt S n) p) n p ↔
      π = betaFiniteCutOrder (betaParametersAt S n) p := by
  unfold betaCutGuard
  have hpair : ∀ a b : Fin 4,
      (betaCmp S (betaCutSC a) (betaCutSC b) (decide (¬ a ≤ b))).disc
        (betaEnv (betaParametersAt S n) p) n p ↔
      lexLE (fun j => (betaFiniteCuts (betaParametersAt S n) p j : ℤ)) a b := by
    intro a b
    rw [betaCmp_disc S hcov hI hp hp2, betaCutSC_val, betaCutSC_val]
    unfold lexLE
    by_cases h : a ≤ b <;> simp [h] <;> omega
  rw [betaChain_disc _ _ _ n p hpair,
    chainHolds_iff_pairwise _ (lexLE_trans _)]
  constructor
  · intro h
    exact lex_unique _ π _ (hπ.trans (List.mergeSort_perm _ _).symm) h
      (betaFiniteCutOrder_pairwise _ _)
  · rintro rfl
    exact betaFiniteCutOrder_pairwise _ _

theorem betaPlusGuard_iff (σ : List (Fin 3)) (hσ : σ.Perm [0, 1, 2]) :
    (betaPlusGuard S σ).disc (betaEnv (betaParametersAt S n) p) n p ↔
      σ = betaPlusOrder fun j => (betaFiniteBounds (betaParametersAt S n) p j : ℚ) := by
  unfold betaPlusGuard
  have hpair : ∀ a b : Fin 3,
      (betaCmp S (betaPlusSC a) (betaPlusSC b) (decide (¬ a ≤ b))).disc
        (betaEnv (betaParametersAt S n) p) n p ↔
      lexLE (fun j : Fin 3 => (betaFiniteBounds (betaParametersAt S n) p j.castSucc : ℤ)) a b := by
    intro a b
    rw [betaCmp_disc S hcov hI hp hp2, betaPlusSC_val _ hp.pos, betaPlusSC_val _ hp.pos]
    unfold lexLE
    by_cases h : a ≤ b <;> simp [h] <;> omega
  rw [betaChain_disc _ _ _ n p hpair,
    chainHolds_iff_pairwise _ (lexLE_trans _)]
  constructor
  · intro h
    exact lex_unique _ σ _ (hσ.trans (List.mergeSort_perm _ _).symm) h
      (betaPlusOrder_pairwise _ _)
  · rintro rfl
    exact betaPlusOrder_pairwise _ _

theorem betaDimGuard_iff (env : List ℤ) (d : ℕ) :
    (betaDimGuard S d).disc env n p ↔ (betaDimI S).disc env n p = d := by
  simp only [betaDimGuard, Guard.disc, IExpr.disc, ICoeff.eval]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · intro h; exact ⟨h.symm.le, h.le⟩

/-- BT-ord: the type tree selects the leaf of the canonical type
`(dimension, cut order, plus order)`. -/
theorem betaTypeTree_disc (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr) :
    (betaTypeTree S leaf).discAt (betaEnv (betaParametersAt S n) p) n p =
      (leaf (betaFiniteChiZero (betaParametersAt S n) p + 3).toNat
        (betaFiniteCutOrder (betaParametersAt S n) p)
        (betaPlusOrder fun j => (betaFiniteBounds (betaParametersAt S n) p j : ℚ))).discAt
          (betaEnv (betaParametersAt S n) p) n p := by
  have hr := betaDimI_range S hcov hI hp hp2 (betaEnv (betaParametersAt S n) p)
  have hdi := betaDimI_disc S hcov hI hp hp2 (betaEnv (betaParametersAt S n) p)
  rw [hdi] at hr
  have hd : ((betaFiniteChiZero (betaParametersAt S n) p + 3).toNat : ℤ) =
      (betaDimI S).disc (betaEnv (betaParametersAt S n) p) n p := by
    rw [hdi]; exact Int.toNat_of_nonneg (by omega)
  unfold betaTypeTree
  refine (betaSelect_disc _ _ _ n p betaDims ((betaFiniteChiZero (betaParametersAt S n) p + 3).toNat) ?_ ?_ ?_).trans ?_
  · simp only [betaDims, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · exact (betaDimGuard_iff S hcov hI hp hp2 _ _).mpr hd.symm
  · intro y hy hg
    have := (betaDimGuard_iff S hcov hI hp hp2 _ _).mp hg
    omega
  refine (betaSelect_disc _ _ _ n p betaCutOrders (betaFiniteCutOrder (betaParametersAt S n) p) ?_ ?_ ?_).trans ?_
  · exact betaCutOrders_mem _ (List.mergeSort_perm _ _)
  · exact (betaCutGuard_iff S hcov hI hp hp2 _ (List.mergeSort_perm _ _)).mpr rfl
  · intro y hy hg
    exact (betaCutGuard_iff S hcov hI hp hp2 _ (betaCutOrders_perm y hy)).mp hg
  refine (betaSelect_disc _ _ _ n p betaPlusOrders (betaPlusOrder fun j => (betaFiniteBounds (betaParametersAt S n) p j : ℚ)) ?_ ?_ ?_).trans ?_
  · exact betaPlusOrders_mem _ (List.mergeSort_perm _ _)
  · exact (betaPlusGuard_iff S hcov hI hp hp2 _ (List.mergeSort_perm _ _)).mpr rfl
  · intro y hy hg
    exact (betaPlusGuard_iff S hcov hI hp hp2 _ (betaPlusOrders_perm y hy)).mp hg
  rfl

end

end

end CatalanCore.Uniform.Content.Generic.UR
