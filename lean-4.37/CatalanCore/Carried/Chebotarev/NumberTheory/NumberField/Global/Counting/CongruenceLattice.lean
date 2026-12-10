/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Modulus

set_option autoImplicit true

public section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The **congruence lattice** of a modulus `𝔪` inside the ideal lattice of `I`: the image in the
mixed space of the fractional ideal `I * 𝔪₀`, whose elements are those of `I` congruent to `0`
modulo `I * 𝔪₀`, where `𝔪₀` is the finite part of `𝔪`. -/
noncomputable def congruenceLattice (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedSpace K) :=
  idealLattice K
    (I * FractionalIdeal.mk0 K ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_zero⟩)

/-- The congruence lattice is the ideal lattice of `I * 𝔪₀`. -/
theorem congruenceLattice_def (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    congruenceLattice 𝔪 I = idealLattice K (I * FractionalIdeal.mk0 K
      ⟨𝔪.finitePart, mem_nonZeroDivisors_of_ne_zero 𝔪.finitePart_ne_zero⟩) :=
  (rfl)

/-- The congruence lattice is a discrete subgroup of the mixed space. -/
instance (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (congruenceLattice 𝔪 I) := by
  unfold congruenceLattice
  infer_instance

open scoped Classical in
/-- The congruence lattice is a full `ℤ`-lattice in the mixed space. -/
instance (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsZLattice ℝ (congruenceLattice 𝔪 I) := by
  unfold congruenceLattice
  infer_instance

/-- The points of the congruence lattice are the images of the elements of `I * 𝔪₀`. -/
@[simp]
theorem mem_congruenceLattice_iff {𝔪 : Modulus K} {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {x : mixedSpace K} :
    x ∈ congruenceLattice 𝔪 I ↔
      ∃ y ∈ (I : FractionalIdeal (𝓞 K)⁰ K) * 𝔪.finitePart, mixedEmbedding K y = x := by
  rw [congruenceLattice_def, mem_idealLattice]
  simp [← FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul]



open scoped Classical in
/-- **The covolume of the congruence lattice** is `N 𝔪₀` times the covolume of the ideal lattice
of `I`. -/
@[simp]
theorem covolume_congruenceLattice (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (congruenceLattice 𝔪 I) =
      Ideal.absNorm 𝔪.finitePart * ZLattice.covolume (idealLattice K I) := by
  rw [congruenceLattice_def, covolume_idealLattice_mul_mk0]

open scoped Classical in
/-- **The covolume of the congruence lattice, per unit norm.**  For an invertible fractional
ideal `I`, the covolume of the congruence lattice of `𝔪` at `I`, divided by `N I`, is
`N 𝔪₀ · √|d_K| / 2 ^ r₂`, where `d_K` is the discriminant and `r₂` the number of complex places
of `K`; in particular it does not depend on `I`. -/
theorem covolume_congruenceLattice_div_absNorm (𝔪 : Modulus K)
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (congruenceLattice 𝔪 I) volume /
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      Ideal.absNorm 𝔪.finitePart * √|(discr K : ℝ)| / 2 ^ nrComplexPlaces K := by
  simp only [covolume_congruenceLattice, covolume_idealLattice, inv_pow]
  field_simp





/-- **The congruence lattice of an integral ideal, upstairs.**  For a nonzero integral ideal `𝔞`,
the congruence lattice of `𝔪` at `mk0 𝔞` is the image under `mixedEmbedding` of the ideal
`𝔞 * 𝔪₀` of `𝓞 K`. -/
@[simp]
theorem coe_congruenceLattice_mk0_eq_image (𝔪 : Modulus K) (𝔞 : (Ideal (𝓞 K))⁰) :
    (congruenceLattice 𝔪 (FractionalIdeal.mk0 K 𝔞) : Set (mixedSpace K)) =
      (fun y : 𝓞 K ↦ mixedEmbedding K (y : K)) ''
        ((𝔞 : Ideal (𝓞 K)) * 𝔪.finitePart : Ideal (𝓞 K)) := by
  ext x
  simp [mem_congruenceLattice_iff, FractionalIdeal.coe_mk0, ← FractionalIdeal.coeIdeal_mul,
    FractionalIdeal.mem_coeIdeal]

end TauCeti.GlobalNumberFields
