/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import CatalanCore.Carried.WeakLaplacian.Analysis.Normed.Operator.Bilinear

/-!
# Derivatives of continuous-linear-map applications

This file records a zero-value rule for differentiating the pointwise application of a varying
continuous linear map. At a zero of the vector-valued argument, the variation of the operator
contributes nothing to the derivative, so the operator-valued map need only be continuous. It also
records the derivative of the pairing `(x, φ) ↦ φ x` of a space with its continuous linear maps
(in particular with its continuous dual), the derivative of the application of a varying continuous
linear map to a fixed vector (or of a varying bilinear map to two fixed vectors, together with the
second derivative of the latter), the product rule
for a varying bilinear map applied to two varying vectors, and the fact that the derivative of a
field of symmetric bilinear maps takes symmetric values. If an endomorphism field has locally
constant square on a fixed vector, its derivative anticommutes with its value on that vector; in
particular each derivative of a family squaring to `-1` anticommutes with it. A continuous linear
map vanishing on a function near a point vanishes on its derivative there. Finally, a family of
continuous linear maps out of a finite-dimensional space is differentiable, or has a given scalar
derivative, within a set or at a point, exactly when each of its evaluations does; this is
how derivatives of families of linear and bilinear maps are tested on vectors. Composing a family
of continuous linear maps on the left with a fixed one composes its derivative with that map. An
injective operator also recovers a vanishing vector derivative when the position derivative and the
derivative of the corresponding affine expression vanish.

## Main declarations

* `HasFDerivWithinAt.clm_apply_of_eq_zero`: the derivative of `y ↦ c y (u y)` at a zero of
  `u`, assuming only continuity of `c`.
* `TauCeti.fderiv_clm_apply_const_apply`: the derivative of `y ↦ c y v` in the direction `w` is
  `Dc(w) v`; `TauCeti.fderiv_clm_apply_const_apply₂` is the form for fields of bilinear maps,
  and `TauCeti.fderiv_fderiv_clm_apply_const_apply₂` is its second-derivative analogue.
* `TauCeti.hasFDerivAt_pairing`: the derivative of the evaluation pairing `(x, φ) ↦ φ x` of a
  space with its continuous linear maps, in particular with its continuous dual.
* `TauCeti.fderiv_bilin_apply`: the product rule for `y ↦ c y (A y) (B y)`.
* `HasDerivWithinAt.clm_apply_self`, `HasDerivAt.clm_apply_self`: the derivative of a
  time-dependent symmetric scalar-valued bilinear form evaluated along a curve.
* `TauCeti.fderiv_apply_apply_comm`: the derivative of a field of bilinear maps that is symmetric
  near a point takes symmetric values there.
* `TauCeti.fderiv_apply_apply_eq_neg_of_eventually_sq`: each derivative of a family of continuous
  linear maps squaring to `-1` near a point anticommutes with its value there.
* `TauCeti.clm_apply_fderiv_eq_zero`: a continuous linear map that vanishes on `g` near a point
  vanishes on the derivative of `g` there.
* `TauCeti.differentiableWithinAt_clm_apply`: a family of continuous linear maps out of a
  finite-dimensional space is differentiable within a set exactly when each evaluation is;
  `TauCeti.differentiableAt_clm_apply` is the pointwise form.
* `TauCeti.hasDerivWithinAt_clm_apply`: such a family of a scalar variable has derivative `c'`
  within a set, at a point of unique differentiability, exactly when each evaluation at `v` has
  derivative `c' v`; `TauCeti.hasDerivAt_clm_apply` is the pointwise form.
* `TauCeti.differentiableWithinAt_clm_apply₂`, `TauCeti.hasDerivWithinAt_clm_apply₂` and their
  pointwise forms: the same criteria for families of bilinear maps, tested on pairs of vectors.
* `HasDerivAt.const_clm_comp`: composing a family of continuous linear maps on the left with a
  fixed continuous linear map composes its derivative with that map.
* `HasDerivAtFilter.bilinearComp`, `HasDerivWithinAt.bilinearComp`, `HasDerivAt.bilinearComp`:
  pulling back a family of bilinear forms along fixed trial maps pulls back its derivative,
  including when the spaces are only seminormed.
* `TauCeti.deriv_eq_zero_of_injective_of_deriv_clm_apply_add_eq_zero`: recover a zero
  derivative through an injective operator when its parameter derivative vanishes.
* `TauCeti.deriv_eq_zero_of_injective_of_deriv_clm_apply_eq_zero`: the unshifted case.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 6.30.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Asymptotics Filter Set
open scoped Topology

variable {𝕜 E F G F' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

namespace TauCeti

/-- Differentiating `y ↦ c y v` for a fixed vector `v` in the direction `w` gives the derivative
of `c` in the direction `w`, applied to `v`. -/
theorem fderiv_clm_apply_const_apply {c : E → F →L[𝕜] F'} {x : E} (hc : DifferentiableAt 𝕜 c x)
    (v : F) (w : E) :
    fderiv 𝕜 (fun y ↦ c y v) x w = fderiv 𝕜 c x w v := by
  rw [fderiv_clm_apply hc (differentiableAt_const v)]
  simp

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]

section Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end Real

end TauCeti

section BilinearComp

variable {V W F G F' : Type*}
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  [SeminormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {c : 𝕜 → V →L[𝕜] W →L[𝕜] F'} {c' : V →L[𝕜] W →L[𝕜] F'}

end BilinearComp

end
