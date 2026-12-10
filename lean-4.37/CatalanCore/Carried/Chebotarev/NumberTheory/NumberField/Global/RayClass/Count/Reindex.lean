/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Global.RayClass.Count.Basic

set_option autoImplicit true

public section

open NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **The ray class count, reindexed by a representative.**  For `𝔞` in the inverse class of `c`,
multiplication by `𝔞` matches the ideals of class `c` with norm at most `x` against the multiples
of `𝔞` of trivial class with norm at most `x * N 𝔞`. -/
private noncomputable def idealClassNormLEEquivDvdIdealClassOneNormLE (𝔪 : Modulus K)
    {c : RayClassGroup 𝔪}
    (𝔞 : integralIdealsPrimeTo 𝔪) (h𝔞 : idealClass 𝔪 𝔞 = c⁻¹) (x : ℝ) :
    {I : integralIdealsPrimeTo 𝔪 // idealClass 𝔪 I = c ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} ≃
      {I : integralIdealsPrimeTo 𝔪 // 𝔞 ∣ I ∧ idealClass 𝔪 I = 1 ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
  ((Equiv.dvd 𝔞).subtypeEquiv fun I ↦ by
    simp only [Equiv.dvd_apply, Submonoid.coe_mul, map_mul, h𝔞, Nat.cast_mul,
      inv_mul_eq_one, mul_comm x]
    -- `N 𝔞` is nonzero, so it cancels from the scaled norm bound
    exact and_congr eq_comm (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp
        (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp 𝔞.prop).1)))).symm).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : integralIdealsPrimeTo 𝔪 ↦ 𝔞 ∣ I) _)

/-- **The counting function as a count of multiples of `𝔞`.**  For `𝔞` in the inverse class of
`c`, the count runs over the multiples of `𝔞` of trivial class, against a norm bound scaled by
`N 𝔞`; any `𝔞` of that class serves, as the left-hand side does not mention it.  This is the
rewrite that trades the class condition for a divisibility condition, where
`rayClassIdealCountingFunction_def` is the one that keeps the class condition. -/
theorem rayClassIdealCountingFunction_eq_card_dvd_and_idealClass_eq_one (𝔪 : Modulus K)
    {c : RayClassGroup 𝔪} (𝔞 : integralIdealsPrimeTo 𝔪) (h𝔞 : idealClass 𝔪 𝔞 = c⁻¹) (x : ℝ) :
    rayClassIdealCountingFunction 𝔪 c x = Nat.card {I : integralIdealsPrimeTo 𝔪 // 𝔞 ∣ I ∧
      idealClass 𝔪 I = 1 ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
        x * Ideal.absNorm (𝔞 : Ideal (𝓞 K))} :=
  -- `rayClassIdealCountingFunction` is not `@[expose]`d, so the step onto the cardinality it is
  -- defined as goes through `rayClassIdealCountingFunction_def` rather than by `rfl`
  (rayClassIdealCountingFunction_def 𝔪 c x).trans <|
    Nat.card_congr <| idealClassNormLEEquivDvdIdealClassOneNormLE 𝔪 𝔞 h𝔞 x

end TauCeti.GlobalNumberFields
