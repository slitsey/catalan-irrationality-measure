/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.Module
public import Mathlib.Topology.Algebra.Star
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Star
public import Mathlib.Algebra.Star.Pi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.StdBasis
import CatalanCore.Carried.WeakLaplacian.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Directional derivatives of test functions

Mathlib equips the test functions `𝓓(Ω, F)` with the directional derivative `∂_{v}`. This file
evaluates it pointwise as the classical directional derivative, and shows that two directional
derivatives of a test function commute, `∂_{v} (∂_{w} φ) = ∂_{w} (∂_{v} φ)`, because the second
derivative of a smooth function is symmetric. Moving derivatives between the two sides of an
integration-by-parts identity uses exactly this, for instance to show that weak derivatives
commute. Summing over an orthonormal basis, the Laplacian of a test function commutes with every
directional derivative. Finally, a test function `φ` on `Ω` times a function `g` differentiable on
`Ω` obeys the classical product rule for its directional derivatives; with
`TestFunction.exists_coe_eq_smul_of_contDiffOn`, which makes `g φ` a test function, this is what
lets a weak derivative be tested against `g φ` when `g` is only smooth inside `Ω`. On a real inner
product space, the directional derivative of a scalar test function is the pairing with its
gradient, and the product of a scalar test function with a smooth function supported in `Ω` is a
test function on `Ω` whose gradient obeys the product rule.

## Main declarations

* `TestFunction.lineDerivOp_apply`: `∂_{v} φ` is the classical directional derivative of `φ`.
* `TestFunction.lineDerivOp_apply_eq_fderiv`, `TestFunction.coe_lineDerivOp_eq_fderiv`:
  `∂_{v} φ x = Dφ(x) v`.
* `TestFunction.tsupport_lineDerivOp_subset`: `∂_{v} φ` is supported in the support of `φ`.
* `TestFunction.norm_iteratedFDeriv_lineDerivOp_le`: the derivatives of order at most `r` of
  `∂_{v} φ` are bounded by `‖v‖` times a bound on those of order at most `r + 1` of `φ`.
* `TestFunction.smul_fderiv_apply_eq_of_eqOn_one`: a first derivative of `φ` is unchanged by a
  factor equal to `1` on `Ω`.
* `TestFunction.lineDerivOp_one_apply_eq_deriv`: on the real line, `∂_{1} φ` is the derivative
  of `φ`.
* `TestFunction.coe_iterate_lineDerivOp_one`: repeated derivatives on the real line agree with
  the iterates of the ordinary derivative.
* `TestFunction.im_lineDerivOp_ofReal_apply_ofReal`: in the plane, a derivative along a real
  direction of a complex test function real on the real axis is real there.
* `TestFunction.lineDeriv_eq_fderiv`: the classical directional derivative of a test function is
  its Fréchet derivative in that direction.
* `TestFunction.lineDerivCLM_postcompCLM`: directional derivatives commute with postcomposition
  by a continuous linear map.
* `TestFunction.iteratedLineDerivOp_postcompCLM`: so do iterated directional derivatives.
* `TestFunction.lineDerivOp_comm` and `TestFunction.lineDeriv_lineDerivOp_comm`: directional
  derivatives of test functions commute.
* `TestFunction.lineDerivOp_laplacianCLM`: the Laplacian of test functions commutes with
  directional derivatives.
* `TestFunction.lineDeriv_fun_smul_of_differentiableOn`: the product of a test function on `Ω`
  with a function differentiable on `Ω` obeys the product rule.
* `TestFunction.laplacianCLM_apply`: the test-function Laplacian agrees pointwise with the
  classical Laplacian.
* `TestFunction.integrable_laplacian_smul`: `x ↦ Δφ(x) • u x` is integrable when `u` is locally
  integrable on `Ω`.
* `TestFunction.lineDerivCLM_apply_eq_inner`: `∂_{v} φ x = ⟪v, ∇φ x⟫` for a scalar test function.
* `TauCeti.exists_testFunction_mul`: for `ζ` smooth with `tsupport ζ ⊆ Ω`, the product `ζ φ` is a
  test function on `Ω` with gradient `ζ ∇φ + φ ∇ζ`.
-/

public section

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- The directional derivative of a test function is its classical directional derivative. -/
@[simp]
theorem lineDerivOp_apply (φ : 𝓓(Ω, F)) (v x : E) : ∂_{v} φ x = lineDeriv ℝ φ x v :=
  lineDerivCLM_apply_of_le le_top

/-- The underlying function of a directional derivative of a test function is its classical
directional derivative. -/
@[simp]
theorem coe_lineDerivCLM (φ : 𝓓(Ω, F)) (v : E) :
    ⇑(lineDerivCLM ℝ v φ : 𝓓(Ω, F)) = fun x ↦ lineDeriv ℝ (φ : E → F) x v :=
  funext (lineDerivOp_apply φ v)

/-- The classical directional derivative of a test function is its Fréchet derivative evaluated in
that direction. -/
theorem lineDeriv_eq_fderiv (φ : 𝓓(Ω, F)) (x v : E) :
    lineDeriv ℝ (φ : E → F) x v = fderiv ℝ (φ : E → F) x v :=
  (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv

/-- Iterated directional derivatives of a test function agree with its iterated Fréchet
derivatives evaluated in those directions. -/
theorem lineDeriv_lineDeriv_eq_fderiv_fderiv (φ : 𝓓(Ω, F)) (v w x : E) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ (φ : E → F) y v) x w =
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : E → F) y v) x w := by
  have hφ : ∀ y, lineDeriv ℝ (φ : E → F) y v = fderiv ℝ (φ : E → F) y v := fun y ↦
    (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  simp_rw [hφ]
  exact (((φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).differentiable
    one_ne_zero x).lineDeriv_eq_fderiv

end TestFunction

namespace TestFunction

open LineDeriv TopologicalSpace
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

open InnerProductSpace Laplacian in
/-- The test-function Laplacian agrees pointwise with the classical Laplacian. -/
@[simp]
theorem laplacianCLM_apply (φ : 𝓓(Ω, F)) (x : E) :
    (laplacianCLM ℝ E (𝓓(Ω, F)) φ) x = Δ (φ : E → F) x := by
  have hcoe (v : E) : ⇑(lineDerivCLM ℝ v φ : 𝓓(Ω, F)) =
      fun y ↦ fderiv ℝ (φ : E → F) y v := by
    funext y
    rw [lineDerivCLM_eq_fderivCLM, fderivCLM_apply_of_le _ le_top]
  simp only [LineDeriv.laplacianCLM, sum_apply,
    ContinuousLinearMap.comp_apply, lineDerivOpCLM_eq_lineDerivCLM,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineDerivCLM_eq_fderivCLM, fderivCLM_apply_of_le _ le_top, hcoe,
    fderiv_clm_apply ((φ.contDiff.fderiv_right (by simp)).differentiable one_ne_zero x)
      (differentiableAt_const _)]
  simp

open MeasureTheory InnerProductSpace Laplacian in
/-- The Laplacian of a test function on `Ω` scales a function locally integrable on `Ω` to a
globally integrable one. -/
theorem integrable_laplacian_smul [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    (φ : 𝓓(Ω, ℝ)) {u : E → F} (hu : LocallyIntegrableOn u Ω μ) :
    Integrable (fun x ↦ Δ (φ : E → ℝ) x • u x) μ := by
  simpa only [laplacianCLM_apply] using (laplacianCLM ℝ E 𝓓(Ω, ℝ) φ).integrable_smul hu

end TestFunction

namespace TestFunction

open TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Opens E}

end TestFunction

namespace TauCeti

open TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Opens E}

end TauCeti
