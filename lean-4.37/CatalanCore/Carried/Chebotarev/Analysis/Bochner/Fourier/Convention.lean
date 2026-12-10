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
public import CatalanCore.Carried.Chebotarev.Analysis.PositiveDefinite.FourierAtom

set_option autoImplicit true

public section

open MeasureTheory Complex
open scoped ComplexOrder FourierTransform

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] {μ : Measure V}




section FourierIntegral

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U]

/-- The Fourier transform written as the integral against the Fourier atom. -/
theorem fourier_eq_integral_fourierAtom_mul (F : U → ℂ) (ξ : U) :
    𝓕 F ξ = ∫ v, fourierAtom ξ v * F v := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul, fourierAtom_eq_fourierChar]

end FourierIntegral

variable {W : Type*} [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [OpensMeasurableSpace W] {ν : Measure W}





section Convolution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]


end Convolution

section Uniqueness

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W]
  [BorelSpace W] [SecondCountableTopology W] [CompleteSpace W]


end Uniqueness

end TauCeti
