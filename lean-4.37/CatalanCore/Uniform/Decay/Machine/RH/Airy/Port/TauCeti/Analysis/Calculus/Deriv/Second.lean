/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

/- Selected declarations carried from Tau Ceti (https://github.com/TauCetiProject/TauCeti),
revision c30e47e9292789d0adcc1e8e491a42a13bafa15a, file TauCeti/Analysis/Calculus/Deriv/Second.lean.
Only the namespace, the imports and the set of retained declarations differ from upstream.
Apache License 2.0; see Port/LICENSE and TAU-CETI.md. -/

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib
public import Mathlib

/-!
# Second derivatives of functions of one variable

Computations of the second derivative `deriv (deriv f)` of a function of one variable.

The `n`-th iterated derivative of `fun x ↦ f (c * x)` is `c ^ n` times the `n`-th iterated
derivative of `f` at `c * x`; in particular its second derivative is `c ^ 2` times the second
derivative of `f` at `c * x`. As for `deriv_comp_mul_left`, no differentiability of `f` is needed,
since Mathlib's derivative is `0` wherever it is undefined. Mathlib's
`iteratedDeriv_comp_const_smul` states the same formula under a `ContDiff` hypothesis.

The second derivative of a quadratic polynomial `a + b s + c s ^ 2` is the constant `2 c`, and
the affine line `t ↦ a + t • b` has constant derivative `b` and vanishing second derivative.

The second derivative of the square root of a quadratic polynomial `Q s = a + b s + c s ^ 2` is
computed where `Q` is positive. Since `2 Q Q'' - Q' ^ 2` is the constant `4 a c - b ^ 2`, it is
`(4 a c - b ^ 2) / (4 Q √Q)`; at `0` this is `(4 a c - b ^ 2) / (4 a √a)`.

Under the change of variables `x = e^y` the operators `x d/dx` and `x² d²/dx²` become `d/dy` and
`d²/dy² - d/dy`: for `v` twice differentiable at `log x`, `x (v ∘ log)'(x) = v'(log x)` and
`x² (v ∘ log)''(x) = v''(log x) - v'(log x)`, and conversely
`(f ∘ exp)''(y) = e^y f'(e^y) + e^{2y} f''(e^y)`. These turn equations of Euler type, whose
coefficients `x` and `x²` degenerate at `0`, into equations with constant coefficients.

If `f′ = f ℓ` near a point `z` and `ℓ` has derivative `ℓ′` at `z`, then `f′` has derivative
`f(z) (ℓ(z) ^ 2 + ℓ′)` at `z`.

For `p` and `φ` differentiable near `z` and `F` differentiable near `φ z`, the product and chain
rules give `(p · (F ∘ φ))′ = p′ · (F ∘ φ) + p · (F′ ∘ φ) · φ′` on a neighbourhood of `z`; if also
`p′`, `φ′` are differentiable at `z` and `F′` at `φ z`, then

`(p · (F ∘ φ))′′ = p′′ · (F ∘ φ) + 2 p′ · (F′ ∘ φ) · φ′ + p · ((F′′ ∘ φ) · φ′ ^ 2 + (F′ ∘ φ) · φ′′)`

at `z`. These formulas transform a linear second-order differential equation under a change of
dependent variable `w = p · u` combined with a change of independent variable `ζ = φ(z)`. Over a
complete field they hold in particular when `p`, `φ` are analytic at `z` and `F` at `φ z`.

## Main results

* `AiryPort.iteratedDeriv_comp_mul_left`: the iterated derivatives of `fun x ↦ f (c * x)`, and
  `AiryPort.deriv_deriv_comp_mul_left` its second derivative.
* `AiryPort.deriv_deriv_fun_add`, `AiryPort.deriv_deriv_fun_sub`: the second derivative of a sum and
  of a difference of functions that are `C²` at the point.
* `AiryPort.deriv_deriv_quadratic`: the second derivative of `s ↦ a + b s + c s ^ 2`.
* `AiryPort.deriv_const_add_smul`, `AiryPort.iteratedDeriv_two_const_add_smul`: the first and
  second derivatives of the affine line `t ↦ a + t • b`.
* `AiryPort.deriv_deriv_sqrt_quadratic`: the second derivative of `s ↦ √(a + b s + c s ^ 2)`, and
  `AiryPort.deriv_deriv_sqrt_quadratic_zero` its value at `0`.
* `AiryPort.sq_mul_deriv_deriv_comp_log`, `AiryPort.deriv_deriv_comp_exp`: the second derivatives
  under the change of variables `x = e^y`.
* `AiryPort.hasDerivAt_deriv_of_eventually_hasDerivAt_mul`: the second derivative of `f` from a
  logarithmic derivative `ℓ` of `f`.
* `AiryPort.deriv_mul_comp_eventuallyEq`, `AiryPort.hasDerivAt_deriv_mul_comp`: the first
  derivative of `p · (F ∘ φ)` near a point and its second derivative at the point, with the
  analytic special cases `AnalyticAt.deriv_mul_comp_eventuallyEq`,
  `AnalyticAt.hasDerivAt_deriv_mul_comp`.

The derivatives of `p · (F ∘ φ)` are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Hypergeometric/FurtherTransformations/Quadratic.lean`.
-/

@[expose] public section

open Filter Real Topology

namespace AiryPort

section CompMul

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The `n`-th iterated derivative of `fun x ↦ f (c * x)` is
`fun x ↦ c ^ n • iteratedDeriv n f (c * x)`, with no differentiability assumption on `f`. -/
theorem iteratedDeriv_comp_mul_left (n : ℕ) (c : 𝕜) (f : 𝕜 → F) :
    iteratedDeriv n (f <| c * ·) = fun x ↦ c ^ n • iteratedDeriv n f (c * x) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_smul]
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, deriv_fun_const_smul_field, deriv_comp_mul_left,
      iteratedDeriv_succ, smul_smul, pow_succ]

/-- The second derivative of `fun x ↦ f (c * x)` at `x` is `c ^ 2 • deriv (deriv f) (c * x)`,
with no differentiability assumption on `f`. -/
theorem deriv_deriv_comp_mul_left (c : 𝕜) (f : 𝕜 → F) (x : 𝕜) :
    deriv (deriv (f <| c * ·)) x = c ^ 2 • deriv (deriv f) (c * x) := by
  simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using
    congrFun (iteratedDeriv_comp_mul_left 2 c f) x

end CompMul

end AiryPort
