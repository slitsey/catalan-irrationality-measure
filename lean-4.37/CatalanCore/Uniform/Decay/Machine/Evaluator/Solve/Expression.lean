module

public import CatalanCore.Uniform.Decay.Machine.Eval.RouteInterval
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open CatalanCore.Uniform.Decay.CurveSign

/-- A rational polynomial expression in parameters and finitely many real integral values. -/
inductive Expr (n m : ℕ) where
  | const : ℚ → Expr n m
  | param : Fin n → Expr n m
  | integral : Fin m → Expr n m
  | add : Expr n m → Expr n m → Expr n m
  | mul : Expr n m → Expr n m → Expr n m
  | neg : Expr n m → Expr n m

namespace Expr

noncomputable def value {n m : ℕ} : Expr n m → (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  | .const c, _, _ => c
  | .param i, x, _ => x i
  | .integral s, _, v => v s
  | .add a b, x, v => a.value x v + b.value x v
  | .mul a b, x, v => a.value x v * b.value x v
  | .neg a, x, v => -a.value x v

noncomputable def column {n m : ℕ} : Expr n m → (Fin n → ℝ) → (Fin m → ℝ) →
    (Fin m → Fin n → ℝ) → Fin n → ℝ
  | .const _, _, _, _, _ => 0
  | .param i, _, _, _, k => if k = i then 1 else 0
  | .integral s, _, _, d, k => d s k
  | .add a b, x, v, d, k => a.column x v d k + b.column x v d k
  | .mul a b, x, v, d, k => a.value x v * b.column x v d k + b.value x v * a.column x v d k
  | .neg a, x, v, d, k => -a.column x v d k

/-- Forward interval automatic differentiation, sharing value and derivative computations. -/
structure Jet (n : ℕ) where
  value : RatInterval
  column : Fin n → RatInterval

def jet {n m : ℕ} : Expr n m → (Fin n → RatInterval) → (Fin m → RatInterval) →
    (Fin m → Fin n → RatInterval) → Jet n
  | .const c, _, _, _ => ⟨RatInterval.point c, fun _ => RatInterval.point 0⟩
  | .param i, x, _, _ => ⟨x i, fun k => RatInterval.point (if k = i then 1 else 0)⟩
  | .integral s, _, v, d => ⟨v s, d s⟩
  | .add a b, x, v, d =>
    let u := a.jet x v d
    let w := b.jet x v d
    ⟨u.value.add w.value, fun k => (u.column k).add (w.column k)⟩
  | .mul a b, x, v, d =>
    let u := a.jet x v d
    let w := b.jet x v d
    ⟨u.value.mul w.value, fun k => (u.value.mul (w.column k)).add (w.value.mul (u.column k))⟩
  | .neg a, x, v, d =>
    let u := a.jet x v d
    ⟨u.value.scale (-1), fun k => (u.column k).scale (-1)⟩

theorem jet_contains {n m : ℕ} (e : Expr n m)
    {X : Fin n → RatInterval} {V : Fin m → RatInterval} {D : Fin m → Fin n → RatInterval}
    {x : Fin n → ℝ} {v : Fin m → ℝ} {d : Fin m → Fin n → ℝ}
    (hx : ∀ i, (X i).Contains (x i)) (hv : ∀ s, (V s).Contains (v s))
    (hd : ∀ s k, (D s k).Contains (d s k)) :
    (e.jet X V D).value.Contains (e.value x v) ∧
      ∀ k, ((e.jet X V D).column k).Contains (e.column x v d k) := by
  induction e with
  | const c =>
    refine ⟨RatInterval.contains_point c, fun k => ?_⟩
    simpa only [jet, column, Rat.cast_zero] using RatInterval.contains_point 0
  | param i =>
    refine ⟨hx i, fun k => ?_⟩
    by_cases he : k = i <;> simpa [jet, column, he] using
      RatInterval.contains_point (if k = i then (1 : ℚ) else 0)
  | integral s => exact ⟨hv s, hd s⟩
  | add a b ha hb =>
    exact ⟨RatInterval.contains_add ha.1 hb.1, fun k => RatInterval.contains_add (ha.2 k) (hb.2 k)⟩
  | mul a b ha hb =>
    exact ⟨RatInterval.contains_mul ha.1 hb.1, fun k => RatInterval.contains_add
      (RatInterval.contains_mul ha.1 (hb.2 k)) (RatInterval.contains_mul hb.1 (ha.2 k))⟩
  | neg a ha =>
    constructor
    · simpa only [jet, value, Rat.cast_neg, Rat.cast_one, neg_one_mul] using RatInterval.contains_scale ha.1 (-1)
    · intro k
      simpa only [jet, column, Rat.cast_neg, Rat.cast_one, neg_one_mul] using RatInterval.contains_scale (ha.2 k) (-1)

end Expr

#print axioms Expr.jet_contains

end CatalanCore.Uniform.Decay.Machine.SolveAux


