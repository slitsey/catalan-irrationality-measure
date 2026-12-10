/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import CatalanCore.Carried.Stirling.Analysis.Complex.SlitPlane
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

public section

open Real

namespace Complex












/-- The inverse of `exp (arg u * r)` is at most `exp (π * |r|)`. -/
theorem inv_exp_arg_mul_le_exp_pi_mul_abs (u : ℂ) (r : ℝ) :
    (Real.exp (u.arg * r))⁻¹ ≤ Real.exp (Real.pi * |r|) := by
  rw [← Real.exp_neg, Real.exp_le_exp]
  calc -(u.arg * r) ≤ |u.arg| * |r| := (neg_le_abs _).trans_eq (abs_mul _ _)
    _ ≤ Real.pi * |r| := by gcongr; exact abs_arg_le_pi _





















end Complex




namespace TauCeti

open Complex Metric Set


end TauCeti
