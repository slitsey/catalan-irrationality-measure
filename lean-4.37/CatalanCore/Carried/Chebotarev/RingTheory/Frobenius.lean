/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.RingTheory.Frobenius

set_option autoImplicit true


public section

open nonZeroDivisors

open scoped Pointwise

namespace IsArithFrobAt

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
  [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S} {σ : G}

/-- Suppose `S` is Noetherian and `Q` is a prime of `S` containing all zero-divisors. If the
action of `G` on `S` is faithful and the extension is unramified at `Q`, then a Frobenius element
of `G` at `Q` is unique. -/
theorem eq_of_isUnramifiedAt [FaithfulSMul G S] [Q.IsPrime] (hQ : Q.primeCompl ≤ S⁰)
    [Algebra.IsUnramifiedAt R Q] [IsNoetherianRing S]
    {τ : G} (hσ : IsArithFrobAt R σ Q) (hτ : IsArithFrobAt R τ Q) : σ = τ :=
  MulSemiringAction.toAlgHom_injective R S (AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ hQ)

/-- **A prime carrying an arithmetic Frobenius over an infinite base is nonzero.** The defining
congruence has the cardinality of `R ⧸ Q ∩ R` as its exponent, so it forces that residue ring to
be finite; over an infinite `R` this rules out `Q = ⊥`. -/
theorem ne_bot [FaithfulSMul R S] [Infinite R] (H : IsArithFrobAt R σ Q) : Q ≠ ⊥ := by
  rintro rfl
  have := H.finite_quotient
  rw [Ideal.under_bot] at this
  exact not_finite_iff_infinite.mpr ‹_› (Finite.of_equiv _ (RingEquiv.quotientBot R).toEquiv)

/-- **Powers of an arithmetic Frobenius raise the exponent.** If `σ` is an arithmetic Frobenius at
`Q`, then `σ ^ n` acts on the residue ring `S ⧸ Q` as the `q ^ n`-th power map, where
`q = #(R ⧸ Q ∩ R)`.

This is the congruence a tower formula rests on: over an intermediate ring whose prime below `Q`
has residue ring of cardinality `q ^ n`, the `n`-th power of a Frobenius over the base satisfies
the defining congruence of a Frobenius over that intermediate ring. -/
theorem mk_pow_smul (H : IsArithFrobAt R σ Q) (n : ℕ) (x : S) :
    Ideal.Quotient.mk Q ((σ ^ n) • x) =
      Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]
    exact H.mk_apply _


/-- A Frobenius element at `Q` is a Frobenius element at any larger ideal `P` with the same
contraction to `R`. -/
theorem of_le {P : Ideal S} (H : IsArithFrobAt R σ Q) (hQP : Q ≤ P)
    (h : P.under R = Q.under R) : IsArithFrobAt R σ P := fun x ↦ by
  rw [h]
  exact hQP (H x)



end IsArithFrobAt

namespace Ideal

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- **Translating a Frobenius fiber.** If `P` is a nonzero prime of `S` above `p` at which `σ` is an
arithmetic Frobenius, then `c • P` is a nonzero prime above `p` at which the conjugate
`τ = c * σ * c⁻¹` is an arithmetic Frobenius. This is the map underlying
`nonempty_frobenius_fiber_equiv_of_isConj`. -/
theorem exists_isArithFrobAt_smul {p : Ideal R} {σ τ c : G} {P : Ideal S}
    (hτ : c * σ * c⁻¹ = τ)
    (h : ∃ (_ : P.IsPrime) (_ : P.LiesOver p) (_ : P ≠ ⊥), IsArithFrobAt R σ P) :
    ∃ (_ : (c • P).IsPrime) (_ : (c • P).LiesOver p) (_ : c • P ≠ ⊥),
      IsArithFrobAt R τ (c • P) := by
  obtain ⟨_, _, hne, hfrob⟩ := h
  refine ⟨inferInstance, inferInstance, ?_, hτ ▸ hfrob.conj c⟩
  simpa using (MulAction.injective c).ne hne



end Ideal
