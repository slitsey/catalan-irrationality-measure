module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.ExpressionDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Defs

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open CatalanCore.Uniform.Decay.CurveSign

abbrev Scalar (n : ℕ) := Expr n 0

namespace Scalar

noncomputable def eval {n : ℕ} (e : Scalar n) (x : Fin n → ℝ) : ℝ := e.value x 0

def rationalValue {n : ℕ} : Scalar n → (Fin n → ℚ) → ℚ
  | .const c, _ => c
  | .param k, x => x k
  | .integral k, _ => Fin.elim0 k
  | .add a b, x => rationalValue a x + rationalValue b x
  | .mul a b, x => rationalValue a x * rationalValue b x
  | .neg a, x => -rationalValue a x

def derivative {n : ℕ} (k : Fin n) : Scalar n → Scalar n
  | .const _ => .const 0
  | .param j => .const (if k=j then 1 else 0)
  | .integral j => Fin.elim0 j
  | .add a b => .add (derivative k a) (derivative k b)
  | .mul a b => .add (.mul a (derivative k b)) (.mul b (derivative k a))
  | .neg a => .neg (derivative k a)

def enclosure {n : ℕ} (e : Scalar n) (lo hi : Fin n → ℚ) : Expr.Jet n :=
  e.jet (fun k => ⟨lo k,hi k⟩) (fun _ => RatInterval.point 0) (fun _ _ => RatInterval.point 0)

noncomputable def differential {n : ℕ} (e : Scalar n) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  e.linear x 0 (fun _ => 0)

theorem rationalValue_cast {n : ℕ} (e : Scalar n) (x : Fin n → ℚ) :
    (e.rationalValue x : ℝ) = e.eval (fun k => (x k : ℝ)) := by
  induction e with
  | const c => rfl
  | param k => rfl
  | integral k => exact Fin.elim0 k
  | add a b ha hb => simpa only [rationalValue, Rat.cast_add, eval,Expr.value] using congrArg₂ (·+·) ha hb
  | mul a b ha hb => simpa only [rationalValue, Rat.cast_mul, eval,Expr.value] using congrArg₂ (·*·) ha hb
  | neg a ha => simpa only [rationalValue,Rat.cast_neg,eval,Expr.value] using congrArg Neg.neg ha

theorem hasFDerivAt {n : ℕ} (e : Scalar n) (x : Fin n → ℝ) :
    HasFDerivAt e.eval (e.differential x) x :=
  e.hasFDerivAt_value (fun k => Fin.elim0 k)

theorem contDiff {n : ℕ} (e : Scalar n) : ContDiff ℝ 1 e.eval := by
  induction e with
  | const c => exact contDiff_const
  | param k => exact (ContinuousLinearMap.proj k : (Fin n → ℝ) →L[ℝ] ℝ).contDiff
  | integral k => exact Fin.elim0 k
  | add a b ha hb =>
    change ContDiff ℝ 1 (fun x => Scalar.eval a x+Scalar.eval b x)
    exact ha.add hb
  | mul a b ha hb =>
    change ContDiff ℝ 1 (fun x => Scalar.eval a x*Scalar.eval b x)
    exact ha.mul hb
  | neg a ha =>
    change ContDiff ℝ 1 (fun x => -Scalar.eval a x)
    exact ha.neg

theorem derivative_value {n : ℕ} (e : Scalar n) (k : Fin n) (x : Fin n → ℝ) :
    (e.derivative k).eval x = e.column x 0 0 k := by
  unfold eval
  induction e with
  | const c => simp [derivative,eval,Expr.value,Expr.column]
  | param j => simp [derivative,eval,Expr.value,Expr.column]; split <;> norm_num
  | integral j => exact Fin.elim0 j
  | add a b ha hb => simp only [derivative,eval,Expr.value,Expr.column,ha,hb]
  | mul a b ha hb => simp only [derivative,eval,Expr.value,Expr.column,ha,hb]
  | neg a ha => simp only [derivative,eval,Expr.value,Expr.column,ha]

theorem differential_column {n : ℕ} (e : Scalar n) (k : Fin n) (x : Fin n → ℝ) :
    e.differential x (Pi.single k 1) = (e.derivative k).eval x := by
  rw [derivative_value]
  change e.linear x 0 (fun _ => 0) (Pi.single k 1) = e.column x 0 0 k
  rw [e.linear_single]
  congr 1

theorem enclosure_contains {n : ℕ} (e : Scalar n) (lo hi : Fin n → ℚ) {x : Fin n → ℝ}
    (hx : InBox lo hi x) :
    (e.enclosure lo hi).value.Contains (e.eval x) ∧
    ∀ k, ((e.enclosure lo hi).column k).Contains ((e.derivative k).eval x) := by
  have h := e.jet_contains (V := fun _ => RatInterval.point 0) (D := fun _ _ => RatInterval.point 0) (v := 0) (d := 0) (fun k => show (⟨lo k,hi k⟩ : RatInterval).Contains (x k) from hx k)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  refine ⟨h.1,fun k => ?_⟩
  rw [derivative_value]
  exact h.2 k

end Scalar

#print axioms Scalar.enclosure_contains
#print axioms Scalar.hasFDerivAt

end CatalanCore.Uniform.Decay.Machine.SolveAux
