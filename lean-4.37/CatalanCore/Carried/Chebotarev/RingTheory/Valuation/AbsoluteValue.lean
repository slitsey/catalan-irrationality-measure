/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.RingTheory.Valuation.Basic

set_option autoImplicit true

public section

namespace Valuation

section AbsoluteValue

variable {K S Γ₀ : Type*} [Ring K] [LinearOrderedCommMonoidWithZero Γ₀]
  [Semiring S] [PartialOrder S] [AddLeftMono S]
  (v : Valuation K Γ₀) (f : Γ₀ →*₀ S) (hf : Monotone f) (hf_zero : ∀ a, f a = 0 ↔ a = 0)
  (hv_zero : ∀ x, v x = 0 ↔ x = 0)

/-- Compose a valuation that vanishes only at zero with a monotone, zero-reflecting
monoid-with-zero homomorphism to obtain an absolute value. -/
def toAbsoluteValue : AbsoluteValue K S :=
  -- Monotonicity and `f 0 = 0` make `f` nonnegative.
  have hf_nonneg (a : Γ₀) : 0 ≤ f a := (map_zero f).symm.trans_le (hf zero_le)
  AbsoluteValue.mk (f.comp v.toMonoidWithZeroHom) (fun x ↦ hf_nonneg (v x))
    (fun x ↦ (hf_zero (v x)).trans (hv_zero x))
    (fun x y ↦ by
      rcases v.map_add' x y with h | h
      · exact (hf h).trans (le_add_of_nonneg_right (hf_nonneg _))
      · exact (hf h).trans (le_add_of_nonneg_left (hf_nonneg _)))



/-- Evaluation of the absolute value obtained by composing a valuation with a monotone,
zero-reflecting monoid-with-zero homomorphism. -/
@[simp]
theorem toAbsoluteValue_apply (x : K) :
    v.toAbsoluteValue f hf hf_zero hv_zero x = f (v x) := (rfl)

end AbsoluteValue

section IsNonarchimedean

variable {K S Γ₀ : Type*} [Ring K] [LinearOrderedCommMonoidWithZero Γ₀]
  [Semiring S] [LinearOrder S] [AddLeftMono S]


end IsNonarchimedean

end Valuation
