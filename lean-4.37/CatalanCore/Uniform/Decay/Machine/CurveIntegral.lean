module

public import CatalanCore.Uniform.Decay.Machine.EP
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

set_option linter.style.longLine false

/-! # The decay machine: the evaluator -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy CatalanCore.Decay.Confluent
open scoped Laplacian ContDiff

/-! ## 3. The evaluator -/

/-- A term `(a + b i) x₁^e₁ ⋯ xₙ^eₙ t^i y^j` of a polynomial in the parameters `x`, the position `t` along a path, and `y`. -/
structure Term (n : ℕ) where
  a : ℚ
  b : ℚ
  e : Fin n → ℕ
  i : ℕ
  j : ℕ

/-- The value of a polynomial. -/
noncomputable def polyVal {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ) (y : ℂ) : ℂ :=
  (p.map fun m => ((m.a : ℂ) + m.b * Complex.I) * (∏ k, (x k : ℂ) ^ m.e k) * (t : ℂ) ^ m.i * y ^ m.j).sum

/-- An integral on a curve: `∫₀¹ (num / den) (x, t, y(t)) dt`, where `y` is the branch of the curve `P(x, t, y) = 0` that is
nearest to `y₀` at the middle of the path, `t = 1/2`. The type states a bound on its integrand: `C (t (1 - t))^(-s)`, with `s < 1`. -/
structure CurveIntegral (n : ℕ) where
  P : List (Term n)
  num : List (Term n)
  den : List (Term n)
  y₀ : ℚ × ℚ
  C : ℚ
  s : ℚ

namespace CurveIntegral

variable {n : ℕ} (A : CurveIntegral n)

/-- `y` is the branch: continuous, on the curve, meeting no branch point or pole inside the path, and nearest to `y₀` at
`t = 1/2`. -/
def IsBranch (x : Fin n → ℝ) (y : ℝ → ℂ) : Prop :=
  ContinuousOn y (Set.Ioo 0 1) ∧
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, polyVal A.P x t (y t) = 0 ∧ deriv (polyVal A.P x t) (y t) ≠ 0 ∧ polyVal A.den x t (y t) ≠ 0) ∧
  ∀ y', polyVal A.P x (1 / 2) y' = 0 → y' ≠ y (1 / 2) → dist (y (1 / 2)) ⟨A.y₀.1, A.y₀.2⟩ < dist y' ⟨A.y₀.1, A.y₀.2⟩

/-- The function being integrated. -/
noncomputable def integrand (x : Fin n → ℝ) (y : ℝ → ℂ) (t : ℝ) : ℂ := polyVal A.num x t (y t) / polyVal A.den x t (y t)

/-- The integrand stays below its stated bound. -/
def Bounded (x : Fin n → ℝ) (y : ℝ → ℂ) : Prop :=
  A.s < 1 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖A.integrand x y t‖ ≤ A.C * (t * (1 - t)) ^ (-(A.s : ℝ))

/-- For all parameters near `x`, the branch exists and the integrand stays below its bound. -/
def BoundedNear (x : Fin n → ℝ) : Prop := ∀ᶠ x' in 𝓝 x, ∃ y, A.IsBranch x' y ∧ A.Bounded x' y

end CurveIntegral

/-- **The evaluator: any integral on any curve, whose integrand stays below its stated bound, can be computed to any accuracy.** `run` is a program: it takes an integral, a box
`[lo, hi]` of parameters and a precision, and may return an interval.

Piece 3 is done when one `Evaluator` is written as a program (a `def` that is not `noncomputable`). -/
structure Evaluator where
  run : ∀ {n : ℕ}, CurveIntegral n → (lo hi : Fin n → ℚ) → (precision : ℕ) → Option (ℚ × ℚ)
  /-- The interval contains the true value (the real part of the integral), for all parameters in the box. -/
  correct : ∀ {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ) (k : ℕ) (I : ℚ × ℚ), run A lo hi k = some I →
    ∀ x : Fin n → ℝ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i) → ∀ y, A.IsBranch x y → A.Bounded x y →
      (I.1 : ℝ) ≤ (∫ t in Set.Ioo (0 : ℝ) 1, A.integrand x y t).re ∧ (∫ t in Set.Ioo (0 : ℝ) 1, A.integrand x y t).re ≤ I.2
  /-- Any accuracy `ε` is reached: at high enough precision, on every small enough box. -/
  accurate : ∀ {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ), A.BoundedNear x → ∀ ε > (0 : ℝ),
    ∃ N : ℕ, ∃ δ > (0 : ℝ), ∀ k ≥ N, ∀ lo hi : Fin n → ℚ, (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) →
      ∃ I, run A lo hi k = some I ∧ (I.2 : ℝ) - I.1 < ε

end CatalanCore.Uniform.Decay.Machine
