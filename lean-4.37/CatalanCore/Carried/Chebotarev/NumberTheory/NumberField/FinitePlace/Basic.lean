/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Algebra.Order.Hom.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.PrimesAbove

import CatalanCore.Carried.Chebotarev.NumberTheory.Padics.HeightOneSpectrum

set_option autoImplicit true


public section
noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

variable {K : Type*} [Field K]

/-- The ring of integers of a field of characteristic zero has infinitely many height-one primes:
every rational prime lies under one. -/
instance [CharZero K] : Infinite (HeightOneSpectrum (𝓞 K)) :=
  Infinite.of_surjective (HeightOneSpectrum.under ℤ) (HeightOneSpectrum.under_surjective ℤ (𝓞 K))

/-- A number field has infinitely many finite places. -/
instance [NumberField K] : Infinite (FinitePlace K) :=
  Infinite.of_surjective (FinitePlace.equivHeightOneSpectrum (K := K))
    (FinitePlace.equivHeightOneSpectrum (K := K)).surjective

end TauCeti

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]
























end NumberField.FinitePlace

namespace NumberField.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]


end NumberField.HeightOneSpectrum
