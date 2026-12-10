/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Regular
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Nontriviality

set_option autoImplicit true


public section

open scoped Pointwise

namespace Ideal

variable {R : Type*} [Ring R] {I J : Ideal R} {S T : Set R}


section Mul

variable {R : Type*} [Semiring R] {I J : Ideal R}






end Mul

section CommSemiring

variable {R : Type*} [CommSemiring R]








end CommSemiring

section Surjective

variable {R : Type*} [Semiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M]
    [Module R N]


end Surjective


section Prod

variable {A S ι : Type*} [CommMonoid A] [CommSemiring S]


end Prod

end Ideal

namespace Submodule

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module A V] [IsScalarTower R A V]


end Submodule

namespace Submodule

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]



end Submodule

namespace Submodule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]



end Submodule

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]



end Submodule

namespace IsSMulRegular

variable {R : Type*} [Semiring R] {a b : R}




end IsSMulRegular

namespace Ideal

section Span

variable {R : Type*} [Semiring R] {a : R} {S S' : Set R}




variable {A : Type*} [Semiring A] {s : Set A}

/-- A left ideal spanned by central elements is two-sided. -/
theorem isTwoSided_span_of_subset_center (hs : s ⊆ Set.center A) :
    (span s).IsTwoSided where
  mul_mem_of_left b hz := by
    refine Submodule.span_induction (p := fun z _ ↦ z * b ∈ span s)
      (fun z hz ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ ?_)
      (fun c x _ hx ↦ ?_) hz
    · rw [← (Semigroup.mem_center_iff.mp (hs hz) b)]
      exact mul_mem_left _ b (subset_span hz)
    · rw [add_mul]
      exact Ideal.add_mem _ hx hy
    · rw [smul_eq_mul, mul_assoc]
      exact mul_mem_left _ c hx

end Span

end Ideal

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A linear functional `f : M → R` carries `I • M` into the ideal `I`: the ideal action on `R`
itself is multiplication, and `f` is linear over it. -/
theorem apply_mem_of_mem_smul_top (f : M →ₗ[R] R) {I : Ideal R} [I.IsTwoSided] {x : M}
    (hx : x ∈ I • (⊤ : Submodule R M)) : f x ∈ I := by
  have := Submodule.smul_top_le_comap_smul_top I f hx
  rwa [Submodule.mem_comap, smul_eq_mul, Ideal.mul_top] at this

end LinearMap

namespace LinearMap

open Submodule

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P]




end LinearMap

namespace Module.Basis

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]


end Module.Basis

namespace Ideal

variable {R ι : Type*} [Semiring R] {N : ι → Type*} [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (N i)]


end Ideal

namespace Module.Basis

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]


end Module.Basis

/-- A supremum of two two-sided ideals is two-sided. -/
instance (priority := low) Ideal.isTwoSided_sup {R : Type*} [Semiring R] (I J : Ideal R)
    [I.IsTwoSided] [J.IsTwoSided] : (I ⊔ J).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact Submodule.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right b hi))
      (Ideal.mem_sup_right (J.mul_mem_right b hj))





namespace Subalgebra

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]


end Subalgebra

namespace Ideal


variable {A : Type*} [CommRing A] {p q : A}





end Ideal

end

public section

