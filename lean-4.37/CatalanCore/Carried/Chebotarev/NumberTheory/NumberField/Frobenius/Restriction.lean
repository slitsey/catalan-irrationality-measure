/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius

set_option autoImplicit true

public section

open Ideal
open scoped NumberField

namespace IsArithFrobAt

variable {K M L : Type*} [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
  [Algebra K L] [IsScalarTower K M L] [Normal K M]

/-- **Arithmetic Frobenius restricts without a power along a normal subextension.**

If `σ ∈ Gal(L/K)` is an arithmetic Frobenius at `Q`, its restriction to a normal intermediate
extension `M/K` is an arithmetic Frobenius at `Q ∩ 𝓞 M`. The exponent on both sides is the
cardinality of `𝓞 K` modulo the contraction of `Q`; `Ideal.under_under` identifies the two
contractions. -/
theorem restrictNormal {Q : Ideal (𝓞 L)} {σ : L ≃ₐ[K] L}
    (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    IsArithFrobAt (𝓞 K) (σ.restrictNormal M) (Q.under (𝓞 M)) := by
  intro x
  rw [Ideal.mem_under, MulSemiringAction.toAlgHom_apply, map_sub,
    NumberField.algebraMap_restrictNormal_smul, map_pow, Ideal.under_under]
  exact hσ (algebraMap (𝓞 M) (𝓞 L) x)

end IsArithFrobAt
