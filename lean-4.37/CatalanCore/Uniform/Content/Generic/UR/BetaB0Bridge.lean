module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Closed
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Cont

/-! # Beta B0: the real point read from the forms, and the atom-cont bridge

At a real `x > 0` the seven forms have fractional parts `T_κ`.  The five lengths are the gaps of the
cuts `T_{π_k}` (in units of `x`), the four bounds are `T₄`, `1 - T₆`, `1 - T₅`, `1/2`.  The
continuous value of an atom expression is `x · valR` at this point (`betaAtomExpr_contAt`); the
continuous value of a gain leaf is `x ·` the maximum (`betaGainExpr_contAt`, `betaGainExprB0_contAt`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- The fractional part of the `κ`th form at `x`. -/
def betaT (S : BetaScheme) (κ : Fin 7) (x : ℝ) : ℝ := betaFormAt S κ x - ⌊betaFormAt S κ x⌋

/-- The `k`th endpoint (in units of `x`): `0`, the cuts in the order `π`, `1`. -/
def betaEndAt (S : BetaScheme) (π : List (Fin 4)) (x : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 5 then 1 else
    betaT S (Fin.castLE (by norm_num) (π[k - 1]?.getD 0)) x

/-- The five lengths at `x` (units of `x`). -/
def betaPointI (S : BetaScheme) (π : List (Fin 4)) (x : ℝ) : Fin 5 → ℝ :=
  fun i => betaEndAt S π x (i.val + 1) - betaEndAt S π x i.val

/-- The four bounds at `x` (units of `x`). -/
def betaPointE (S : BetaScheme) (x : ℝ) : Fin 4 → ℝ :=
  ![betaT S 4 x, 1 - betaT S 6 x, 1 - betaT S 5 x, 1 / 2]

theorem betaRes_contAt (S : BetaScheme) (κ : Fin 7) (env : List ℤ) (x : ℝ) :
    (betaRes S κ).contAt env x = x * betaT S κ x := by
  simp only [betaRes, GExpr.contAt, ReciprocalAffine.cont, betaForm_cont, betaT]

theorem betaAff_contAt (a b c : ℚ) (env : List ℤ) (x : ℝ) :
    (betaAff a b c).contAt env x = (a : ℝ) + (b : ℝ) * x := by
  simp [betaAff, GExpr.contAt, betaC, Coeff.eval, ICoeff.eval]

theorem betaZeroE_contAt (env : List ℤ) (x : ℝ) : betaZeroE.contAt env x = 0 := by
  simp [betaZeroE, GExpr.contAt, Coeff.eval, ICoeff.eval]

theorem betaSumE_contAt (env : List ℤ) (x : ℝ) (l : List GExpr) :
    (betaSumE l).contAt env x = (l.map fun e => e.contAt env x).sum := by
  induction l with
  | nil => simp [betaSumE, betaZeroE_contAt]
  | cons a l ih =>
    simp only [betaSumE, List.foldr_cons, GExpr.contAt, List.map_cons, List.sum_cons]
    rw [← betaSumE, ih]

theorem betaEndE_contAt (S : BetaScheme) (π : List (Fin 4)) (k : ℕ) (env : List ℤ) (x : ℝ) :
    (betaEndE S π k).contAt env x = x * betaEndAt S π x k := by
  unfold betaEndE betaEndAt
  by_cases h0 : k = 0
  · simp [h0, betaZeroE_contAt]
  by_cases h5 : k = 5
  · simp [h5, betaAff_contAt]
  · simp only [h0, h5, if_false]
    exact betaRes_contAt S _ env x

theorem betaLenE_contAt (S : BetaScheme) (π : List (Fin 4)) (i : Fin 5) (env : List ℤ) (x : ℝ) :
    (betaLenE S π i).contAt env x = x * betaPointI S π x i := by
  simp only [betaLenE, GExpr.contAt, betaEndE_contAt, betaPointI]
  push_cast
  ring

theorem betaScE_contAt (S : BetaScheme) (c : BetaSC) (env : List ℤ) (x : ℝ) :
    (betaScE S c).contAt env x = x * ((c.u : ℝ) + (c.ε : ℝ) * betaT S c.κ x) := by
  simp only [betaScE, GExpr.contAt, betaAff_contAt, betaRes_contAt]
  push_cast
  ring

theorem betaBoundE_contAt (S : BetaScheme) (j : Fin 4) (env : List ℤ) (x : ℝ) :
    (betaBoundE S j).contAt env x = x * betaPointE S x j := by
  fin_cases j
  · simp [betaBoundE, betaScE_contAt, betaPlusSC, betaPointE]
  · simp [betaBoundE, betaScE_contAt, betaPlusSC, betaPointE]
    try (left; trivial)
  · simp [betaBoundE, betaScE_contAt, betaPlusSC, betaPointE]
    try (left; trivial)
  · simp [betaBoundE, betaAff_contAt, betaPointE]; ring

/-- The bridge: the continuous value of an atom expression is `x · valR` at the point of `x`. -/
theorem betaAtomExpr_contAt (S : BetaScheme) (π : List (Fin 4)) (A : BetaEulerAtom)
    (env : List ℤ) (x : ℝ) :
    (betaAtomExpr S π A).contAt env x = x * A.valR (betaPointI S π x) (betaPointE S x) := by
  unfold betaAtomExpr BetaEulerAtom.valR
  rw [betaSumE_contAt]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append,
    List.sum_ofFn, Function.comp_def, GExpr.contAt, betaLenE_contAt, betaBoundE_contAt,
    betaAff_contAt]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, Rat.cast_intCast]
  push_cast
  ring

theorem foldr_max_contAt {α : Type} (env : List ℤ) (x : ℝ) (hx : 0 ≤ x) (e : α → GExpr)
    (v : α → ℝ) (hv : ∀ a, (e a).contAt env x = x * v a) (l : List α) :
    (l.foldr (fun a acc => GExpr.max (e a) acc) betaZeroE).contAt env x =
      x * l.foldr (fun a acc => max (v a) acc) 0 := by
  induction l with
  | nil => simp [betaZeroE_contAt]
  | cons a l ih =>
    simp only [List.foldr_cons, GExpr.contAt, hv, ih]
    rw [mul_max_of_nonneg _ _ hx]

theorem betaGainExpr_contAt (S : BetaScheme) (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3))
    (env : List ℤ) (x : ℝ) (hx : 0 ≤ x) :
    (betaGainExpr S d π σ).contAt env x =
      x * betaFullMax d π σ (betaPointI S π x) (betaPointE S x) := by
  unfold betaGainExpr betaFullMax maxR
  exact foldr_max_contAt env x hx _ (fun a => betaIdxValR d π σ a (betaPointI S π x) (betaPointE S x))
    (fun a => betaAtomExpr_contAt S π _ env x) _

theorem betaGainExprB0_contAt (S : BetaScheme) (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3))
    (env : List ℤ) (x : ℝ) (hx : 0 ≤ x) :
    (betaGainExprB0 S d π σ).contAt env x =
      x * betaB0Max d π σ (betaPointI S π x) (betaPointE S x) := by
  unfold betaGainExprB0 betaB0Max maxR
  refine foldr_max_contAt env x hx _
    (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) (betaPointI S π x) (betaPointE S x))
    (fun b => ?_) _
  rw [betaAtomExpr_contAt, betaB0Atom_valR]

/-- Leaf agreement from the main theorem and feasibility. -/
theorem betaLeaf_agree_of_main (S : BetaScheme) (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3))
    (env : List ℤ) (x : ℝ) (hx : 0 ≤ x)
    (h : betaFullMax d π σ (betaPointI S π x) (betaPointE S x) =
      betaB0Max d π σ (betaPointI S π x) (betaPointE S x)) :
    (betaGainExpr S d π σ).contAt env x = (betaGainExprB0 S d π σ).contAt env x := by
  rw [betaGainExpr_contAt S d π σ env x hx, betaGainExprB0_contAt S d π σ env x hx, h]

end

end CatalanCore.Uniform.Content.Generic.UR
