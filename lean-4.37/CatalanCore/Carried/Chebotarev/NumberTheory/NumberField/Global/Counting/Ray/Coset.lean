/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.Counting.CongruenceLattice
public import CatalanCore.Carried.Chebotarev.RingTheory.Ideal.CoprimeCoset

set_option autoImplicit true

public section

open IsDedekindDomain NumberField NumberField.mixedEmbedding

open scoped Pointwise nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **The elements congruent to one map onto a coset of the congruence lattice.**  For a nonzero
integral ideal `𝔞` and an element `ξ` of `𝔞` congruent to one modulo `𝔪₀`, the elements of `𝔞`
congruent to one modulo `𝔪₀` map onto the translate of
`congruenceLattice 𝔪 (FractionalIdeal.mk0 K 𝔞)` by the image of `ξ`.

Such a `ξ` is what `Ideal.isCoprime_iff_exists_mem_and_sub_one_mem` extracts from
coprimality of `𝔞` and `𝔪₀`, and the lattice on the right does not involve `ξ`: two such
choices give translates of the same lattice. -/
theorem image_setOf_mem_and_sub_one_mem_eq_vadd_congruenceLattice (𝔪 : Modulus K)
    (𝔞 : (Ideal (𝓞 K))⁰) {ξ : 𝓞 K} (hξ𝔞 : ξ ∈ (𝔞 : Ideal (𝓞 K))) (hξ𝔪 : ξ - 1 ∈ 𝔪.finitePart) :
    (fun y : 𝓞 K ↦ mixedEmbedding K (y : K)) ''
        {α : 𝓞 K | α ∈ (𝔞 : Ideal (𝓞 K)) ∧ α - 1 ∈ 𝔪.finitePart} = mixedEmbedding K (ξ : K) +ᵥ
          (congruenceLattice 𝔪 (FractionalIdeal.mk0 K 𝔞) : Set (mixedSpace K)) := by
  rw [Ideal.setOf_mem_and_sub_one_mem_eq_vadd_mul hξ𝔞 hξ𝔪, coe_congruenceLattice_mk0_eq_image]
  -- `rw` cannot finish here: the map in the statement is the coercion of the composite ring hom
  -- only up to unfolding, and `rw` matches syntactically
  exact Set.image_vadd_distrib ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)) ξ _

end TauCeti.GlobalNumberFields
