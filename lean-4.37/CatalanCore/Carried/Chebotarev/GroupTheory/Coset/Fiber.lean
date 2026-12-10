/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.End
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit true

public section

/-- **A nonempty fiber is a copy of the kernel**, in the subtype form: given `ha : f a = b`, the
fiber over `b` is `a` times the kernel. Mathlib's `MonoidHom.fiberEquivKer` is the same map at
`[Group H]`, stated on the set preimage `f ⁻¹' {f a}`; the codomain of a kernel needs only
`MulOneClass`, which is where this is built. -/
@[to_additive
/-- **A nonempty fiber is a copy of the kernel**, in the subtype form: given `ha : f a = b`, the
fiber over `b` is `a` plus the kernel. Mathlib's `AddMonoidHom.fiberEquivKer` is the same map at
`[AddGroup H]`, stated on the set preimage `f ⁻¹' {f a}`; the codomain of a kernel needs only
`AddZeroClass`, which is where this is built. -/]
def MonoidHom.subtypeFiberEquivKer {G H : Type*} [Group G] [MulOneClass H] (f : G →* H) {b : H}
    {a : G} (ha : f a = b) : {x : G // f x = b} ≃ f.ker where
  toFun x := ⟨a⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, x.property, ← ha, ← map_mul, inv_mul_cancel, map_one]⟩
  invFun t := ⟨a * t, by rw [map_mul, MonoidHom.mem_ker.mp t.property, mul_one, ha]⟩
  left_inv _ := Subtype.ext (mul_inv_cancel_left a _)
  right_inv _ := Subtype.ext (inv_mul_cancel_left a _)



/-- **A nonempty fiber has as many elements as the kernel.** -/
@[to_additive
/-- **A nonempty fiber has as many elements as the kernel.** -/]
theorem MonoidHom.card_fiber_eq_card_ker {G H : Type*} [Group G] [MulOneClass H] (f : G →* H)
    {b : H} {a : G} (ha : f a = b) :
    Nat.card {x : G // f x = b} = Nat.card f.ker :=
  Nat.card_congr (f.subtypeFiberEquivKer ha)




/-- **A product along a surjective homomorphism.** Every fiber of a surjective `f` is a copy of
its kernel, so the product of `g ∘ f` over `G` is the product of `g` over `H`, raised to the
order of the kernel. -/
@[to_additive
/-- **A sum along a surjective homomorphism.** Every fiber of a surjective `f` is a copy of its
kernel, so the sum of `g ∘ f` over `G` is the order of the kernel times the sum of `g` over
`H`. -/]
theorem MonoidHom.prod_comp_of_surjective {G H M : Type*} [Group G] [MulOneClass H]
    [CommMonoid M] [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f)
    (g : H → M) : ∏ x, g (f x) = (∏ y, g y) ^ Nat.card f.ker := by
  classical
  rw [← Fintype.prod_fiberwise f (fun x ↦ g (f x)), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  obtain ⟨a, ha⟩ := hf y
  rw [← f.card_fiber_eq_card_ker ha, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.prod_const]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [x.property]


namespace TauCeti


end TauCeti

end
