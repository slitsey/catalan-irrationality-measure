/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone

set_option autoImplicit true

public section

open NumberField

namespace NumberField.mixedEmbedding

variable {K : Type*} [Field K]


end NumberField.mixedEmbedding

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K]

/-- The unit action on the mixed space is commutative: it is multiplication by the mixed embedding
of a unit, and the mixed space is a commutative ring.

This is Mathlib's `smulCommClass_self`, registered explicitly because instance search does not
find it for this action; with it, `smul_comm` applies to two units. -/
instance : SMulCommClass (𝓞 K)ˣ (𝓞 K)ˣ (mixedEmbedding.mixedSpace K) :=
  smulCommClass_self (𝓞 K)ˣ (mixedEmbedding.mixedSpace K)

/-- The unit action on the mixed space commutes with the real scalar action. -/
instance : SMulCommClass (𝓞 K)ˣ ℝ (mixedEmbedding.mixedSpace K) where
  smul_comm u c x := by
    simpa only [mixedEmbedding.unitSMul_smul] using
      mul_smul_comm c (mixedEmbedding K (u : K)) x

/-- The action of a fixed unit on the mixed space is continuous: it is multiplication by a fixed
element of a topological ring.

Through Mathlib's `ContinuousConstSMul.toMeasurableConstSMul` this also provides the
`MeasurableConstSMul` instance, so `measurable_const_smul` applies and `measurePreserving_smul`
and the `IsFundamentalDomain` lemmas become available wherever the action is also
measure-preserving. -/
instance : ContinuousConstSMul (𝓞 K)ˣ (mixedEmbedding.mixedSpace K) :=
  ⟨fun u ↦ by
    simpa only [mixedEmbedding.unitSMul_smul] using
      continuous_const_mul (mixedEmbedding K (u : K))⟩

/-- **The unit action on the mixed space is faithful away from zero.**  A unit fixes the image of
a nonzero element of `K` exactly when it is the identity. -/
theorem unitSMul_mixedEmbedding_eq_self_iff [NumberField K] {x : K} (hx : x ≠ 0)
    {u : (𝓞 K)ˣ} : u • mixedEmbedding K x = mixedEmbedding K x ↔ u = 1 := by
  rw [mixedEmbedding.unitSMul_smul, ← map_mul, (mixedEmbedding_injective K).eq_iff,
    mul_eq_right₀ hx]
  simp

end TauCeti.NumberField.Units

namespace Units

variable {K : Type*} [Field K]




end Units

open NumberField.mixedEmbedding

namespace TauCeti.NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K]


end TauCeti.NumberField.mixedEmbedding
