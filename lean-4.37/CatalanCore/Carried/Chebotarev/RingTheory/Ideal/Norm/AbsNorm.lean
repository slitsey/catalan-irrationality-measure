/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import CatalanCore.Carried.Chebotarev.Data.ZMod.Divisibility
import CatalanCore.Carried.Chebotarev.RingTheory.Norm.Congruence

set_option autoImplicit true

public section

namespace Submodule


end Submodule

namespace Ideal

variable {R R' : Type*} [CommRing R] [CommRing R'] [IsDedekindDomain R] [IsDedekindDomain R']




/-- In a Dedekind domain with finite quotients, the absolute norm of a nonzero ideal stays
nonzero when cast into any `AddMonoidWithOne` of characteristic zero, such as `ℝ` or `ℂ`. -/
theorem natCast_absNorm_ne_zero [Ring.HasFiniteQuotients R] {α : Type*} [AddMonoidWithOne α]
    [CharZero α] {I : Ideal R} (hI : I ≠ ⊥) : (absNorm I : α) ≠ 0 :=
  Nat.cast_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hI)



end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

/-- The absolute norm of a height-one prime of a Dedekind domain with finite quotients stays
nonzero when cast into any `AddMonoidWithOne` of characteristic zero. This is
`Ideal.natCast_absNorm_ne_zero` for `P.asIdeal`, stated for use with dot notation. -/
theorem natCast_absNorm_ne_zero {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] {α : Type*} [AddMonoidWithOne α] [CharZero α]
    (P : HeightOneSpectrum R) : (Ideal.absNorm P.asIdeal : α) ≠ 0 :=
  Ideal.natCast_absNorm_ne_zero P.ne_bot

end IsDedekindDomain.HeightOneSpectrum

namespace Int



end Int

section AbsNormCongruence

variable {S : Type*} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]


/-- **Congruent elements with norms of nonnegative product generate ideals of congruent norms.**
If `a ≡ b` modulo the ideal `(m)` of a Dedekind domain `S` that is free of finite rank over `ℤ`,
and `N(a) N(b) ≥ 0`, then the absolute norms of `(a)` and `(b)` are congruent modulo `m`. -/
theorem Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem [IsDedekindDomain S]
    {m : ℕ}
    {a b : S} (hab : 0 ≤ Algebra.norm ℤ a * Algebra.norm ℤ b)
    (h : a - b ∈ Ideal.span {(m : S)}) :
    (Ideal.absNorm (Ideal.span {a}) : ZMod m) = Ideal.absNorm (Ideal.span {b}) := by
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton]
  exact ZMod.natCast_natAbs_eq_of_mul_nonneg hab (Algebra.intCast_norm_eq_of_sub_mem_span_natCast h)

end AbsNormCongruence

namespace Submodule

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.IsTorsionFree R M]


end Submodule
