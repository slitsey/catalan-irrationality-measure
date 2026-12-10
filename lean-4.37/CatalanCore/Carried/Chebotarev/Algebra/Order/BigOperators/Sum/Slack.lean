/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit true

public section

namespace Finset

/-- **A term-by-term lower bound, summed.** If every `a i` is within `η'` below `d i` on `s`, and
`η` dominates the accumulated slack `#s • η'`, then `∑ d - η ≤ ∑ a`.

Purely additive: no multiplication, no linearity, no antisymmetry and no strict monotonicity are
used, so this lives in a preordered additive group rather than an ordered ring. A caller working
in a ring rewrites the `nsmul` with `nsmul_eq_mul`. -/
theorem sum_sub_le_sum_of_forall_sub_le {ι M : Type*} [AddCommGroup M] [Preorder M]
    [IsOrderedAddMonoid M] {s : Finset ι} {d a : ι → M} {η η' : M}
    (ha : ∀ i ∈ s, d i - η' ≤ a i) (hη : #s • η' ≤ η) :
    (∑ i ∈ s, d i) - η ≤ ∑ i ∈ s, a i :=
  (sub_le_sub_left hη _).trans <| by simpa [sum_sub_distrib] using sum_le_sum ha

end Finset
