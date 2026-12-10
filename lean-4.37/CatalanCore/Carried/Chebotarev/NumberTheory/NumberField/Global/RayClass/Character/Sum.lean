/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Character.Basic
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Count.Basic
public import CatalanCore.Carried.Chebotarev.Order.Northcott.Basic

set_option autoImplicit true

public section

namespace TauCeti.GlobalNumberFields

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **The partial sum of a ray class character.**  The inclusive summatory function, in the sense
of `TauCeti.summatory`, of `χ.onIdeals` over the nonzero integral ideals prime to the finite part
of `𝔪`, graded by the absolute norm. -/
noncomputable def rayClassCharacterPartialSum
    (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (x : ℝ) : ℂ :=
  summatory (fun I : integralIdealsPrimeTo 𝔪 ↦ Ideal.absNorm (I : Ideal (𝓞 K)))
    (fun I ↦ (χ.onIdeals I : ℂ)) x

open scoped Classical in
/-- **The partial sum as the `finsum` defining it.**  The rewrite rule turning
`rayClassCharacterPartialSum` into the sum of `χ.onIdeals` over the integral ideals prime to `𝔪`
of norm at most `x`. -/
theorem rayClassCharacterPartialSum_def (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (x : ℝ) :
    rayClassCharacterPartialSum 𝔪 χ x =
      ∑ᶠ I : {I : integralIdealsPrimeTo 𝔪 // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x},
        (χ.onIdeals (I : integralIdealsPrimeTo 𝔪) : ℂ) := by
  rw [rayClassCharacterPartialSum, summatory_apply, ← finsum_mem_coe_finset, coe_normLE]
  exact (finsum_set_coe_eq_finsum_mem _).symm

/-- **A character partial sum is the weighted combination of the class counts.**  The partial sum
of `χ` over the integral ideals prime to `𝔪` of norm at most `x` is the sum of the ray class
counting functions, each weighted by the value `χ` takes on its class. -/
theorem rayClassCharacterPartialSum_eq_sum (𝔪 : Modulus K) [Fintype (RayClassGroup 𝔪)]
    (χ : RayClassCharacter 𝔪) (x : ℝ) :
    rayClassCharacterPartialSum 𝔪 χ x =
      ∑ c : RayClassGroup 𝔪, (χ c : ℂ) * rayClassIdealCountingFunction 𝔪 c x := by
  have : Fintype {I : integralIdealsPrimeTo 𝔪 //
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := Fintype.ofFinite _
  have (c : RayClassGroup 𝔪) : Fintype {I : integralIdealsPrimeTo 𝔪 //
      idealClass 𝔪 I = c ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} := Fintype.ofFinite _
  -- regroup the ideals of norm at most `x` by ray class
  rw [rayClassCharacterPartialSum_def, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (idealClassSigmaEquiv 𝔪 x), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  -- on the fibre over `c` the character is constantly `χ c`, so the block is a multiple of it
  simp only [RayClassCharacter.onIdeals_apply, idealClassSigmaEquiv_apply_coe]
  rw [Finset.sum_eq_card_nsmul fun p _ ↦ by rw [p.property.1]]
  simp [rayClassIdealCountingFunction_def, mul_comm]

end TauCeti.GlobalNumberFields
