module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.PolynomialCode
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux

open Lowner.Integrals

namespace PolynomialCode

/-- The real differential in the parameter and radical variables, with path position fixed. -/
noncomputable def linear {n : ℕ} : Expression n → (Fin n → ℝ) → ℝ → ℂ →
    (((Fin n → ℝ) × ℂ) →L[ℝ] ℂ)
  | .constant _ _, _, _, _ => 0
  | .parameter k, _, _, _ => Complex.ofRealCLM.comp ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ _ _))
  | .position, _, _, _ => 0
  | .radical, _, _, _ => ContinuousLinearMap.snd ℝ _ _
  | .add p q, x, t, y => linear p x t y + linear q x t y
  | .mul p q, x, t, y => p.value x t y • linear q x t y + q.value x t y • linear p x t y

theorem hasFDerivAt_value {n : ℕ} (p : Expression n) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    HasFDerivAt (fun u : (Fin n → ℝ) × ℂ => p.value u.1 t u.2) (linear p x t y) (x,y) := by
  induction p with
  | constant a b => exact hasFDerivAt_const (𝕜 := ℝ) ((a : ℂ)+b*Complex.I) (x,y)
  | parameter k =>
    let L : ((Fin n → ℝ) × ℂ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℂ))
    change HasFDerivAt L L (x,y)
    exact L.hasFDerivAt
  | position => exact hasFDerivAt_const (𝕜 := ℝ) (t : ℂ) (x,y)
  | radical => exact (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℂ).hasFDerivAt
  | add p q hp hq => simpa only [Expression.value, linear, Pi.add_def] using hp.add hq
  | mul p q hp hq => simpa only [Expression.value, linear, Pi.mul_def] using hp.mul hq

theorem linear_parameter {n : ℕ} (p : Expression n) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) (k : Fin n) :
    linear p x t y (Pi.single k 1,0) = (parameter k p).value x t y := by
  induction p with
  | constant a b => simp [linear, parameter, Expression.value]
  | parameter i =>
    by_cases h : i = k
    · subst i; simp [linear, parameter, Expression.value]
    · simp [linear, parameter, Expression.value, Pi.single_eq_of_ne h, h]
  | position => simp [linear, parameter, Expression.value]
  | radical => simp [linear, parameter, Expression.value]
  | add p q hp hq => simp only [linear, parameter, Expression.value, ContinuousLinearMap.add_apply, hp, hq]
  | mul p q hp hq =>
    simp only [linear, parameter, Expression.value, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hp, hq]
    ring

theorem linear_radical {n : ℕ} (p : Expression n) (x : Fin n → ℝ) (t : ℝ) (y h : ℂ) :
    linear p x t y (0,h) = (radical p).value x t y * h := by
  induction p with
  | constant a b => simp [linear, radical, Expression.value]
  | parameter i => simp [linear, radical, Expression.value]
  | position => simp [linear, radical, Expression.value]
  | radical => simp [linear, radical, Expression.value]
  | add p q hp hq => simp only [linear, radical, Expression.value, ContinuousLinearMap.add_apply, hp, hq]; ring
  | mul p q hp hq =>
    simp only [linear, radical, Expression.value, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hp, hq]
    ring

theorem hasDerivAt_radical {n : ℕ} (p : Expression n) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) :
    HasDerivAt (fun z => p.value x t z) ((radical p).value x t y) y := by
  induction p with
  | constant a b => simpa [radical, Expression.value] using hasDerivAt_const y ((a : ℂ)+b*Complex.I)
  | parameter i => simpa [radical, Expression.value] using hasDerivAt_const y (x i : ℂ)
  | position => simpa [radical, Expression.value] using hasDerivAt_const y (t : ℂ)
  | radical => simpa [radical, Expression.value, id_eq] using hasDerivAt_id' y
  | add p q hp hq => simpa only [radical, Expression.value, Pi.add_def] using hp.add hq
  | mul p q hp hq => simpa only [radical, Expression.value, Pi.mul_def] using hp.mul hq

theorem contDiff_value {n : ℕ} (p : Expression n) :
    ContDiff ℝ 1 (fun u : ((Fin n → ℝ) × ℝ) × ℂ => p.value u.1.1 u.1.2 u.2) := by
  induction p with
  | constant a b => exact contDiff_const
  | parameter k =>
    have hh : ContDiff ℝ 1 (fun u : ((Fin n → ℝ) × ℝ) × ℂ => u.1.1 k) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp hh
  | position =>
    have hh : ContDiff ℝ 1 (fun u : ((Fin n → ℝ) × ℝ) × ℂ => u.1.2) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp hh
  | radical => exact contDiff_snd
  | add p q hp hq => simpa only [Expression.value, Pi.add_def] using hp.add hq
  | mul p q hp hq => simpa only [Expression.value, Pi.mul_def] using hp.mul hq

theorem contDiff_polyVal {n : ℕ} (p : List (Term n)) :
    ContDiff ℝ 1 (fun u : ((Fin n → ℝ) × ℝ) × ℂ => polyVal p u.1.1 u.1.2 u.2) := by
  simpa only [ofTerms_value] using contDiff_value (ofTerms p)

end PolynomialCode

#print axioms PolynomialCode.hasFDerivAt_value
#print axioms PolynomialCode.linear_parameter
#print axioms PolynomialCode.linear_radical
#print axioms PolynomialCode.contDiff_polyVal

end CatalanCore.Uniform.Decay.Machine.SolveAux


