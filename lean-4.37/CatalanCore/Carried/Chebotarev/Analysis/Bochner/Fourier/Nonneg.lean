/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import CatalanCore.Carried.Chebotarev.Analysis.Bochner.Fourier.Convention
import CatalanCore.Carried.Chebotarev.Analysis.Fourier.Continuous

set_option autoImplicit true

public section

open Complex ComplexConjugate Filter MeasureTheory
open scoped ComplexOrder FourierTransform Topology

namespace TauCeti

/-! ### A simple-function expansion for integrals of compositions -/

section SimpleFuncExpansion

variable {α : Type*} [MeasurableSpace α]




end SimpleFuncExpansion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-! ### Consequences of positive definiteness for a subtraction kernel -/

section KernelConsequences

variable {ψ : V → ℂ}


end KernelConsequences

/-! ### Step A: the positive-definite double integral has nonnegative real part -/




















/-- The Fourier transform of a conjugate-symmetric function, on a finite-dimensional real
inner-product space, has vanishing imaginary part. No regularity assumption on `F` is needed: if
the integral defining `𝓕 F ξ` diverges it is Mathlib's default value `0`, whose imaginary part
vanishes. -/
theorem fourier_im_eq_zero_of_map_neg_eq_conj (F : V → ℂ)
    (hsymm : ∀ v : V, F (-v) = conj (F v)) (ξ : V) :
    (𝓕 F ξ).im = 0 := by
  -- Each step (`Real.fourier_eq`, `integral_conj`, `integral_neg_eq_self`) is an equality that
  -- survives a divergent integral, both sides then being the default value `0`.
  rw [fourier_eq_integral_fourierAtom_mul F ξ]
  have hconj : conj (∫ v, fourierAtom ξ v * F v) = ∫ v, fourierAtom ξ v * F v := by
    rw [← integral_conj]
    have hpt : ∀ v : V, conj (fourierAtom ξ v * F v) = fourierAtom ξ (-v) * F (-v) := by
      intro v
      rw [map_mul, ← hsymm v]
      congr 1
      rw [fourierAtom_eq_fourierChar, fourierAtom_eq_fourierChar,
        Circle.starRingEnd_addChar]
      simp [inner_neg_left]
    simp_rw [hpt]
    exact integral_neg_eq_self (fun v => fourierAtom ξ v * F v) volume
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- The Fourier transform of a conjugate-symmetric function on a finite-dimensional real
inner-product space is real: it equals the coercion of its own real part. -/
theorem fourier_eq_re_of_map_neg_eq_conj (F : V → ℂ)
    (hsymm : ∀ v : V, F (-v) = conj (F v)) (ξ : V) :
    𝓕 F ξ = ((𝓕 F ξ).re : ℂ) := by
  refine Complex.ext (by simp) ?_
  simp [fourier_im_eq_zero_of_map_neg_eq_conj F hsymm ξ]














end TauCeti
