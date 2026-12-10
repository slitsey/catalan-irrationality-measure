/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.Algebra.Group.Subgroup.ZPowers
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.FixedField
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Frobenius.DecompositionGroup

set_option autoImplicit true

public section

open IntermediateField

open scoped NumberField Pointwise

namespace Ideal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]








omit [IsGalois K L] in
/-- **The residue degree below a fixed field.**  For any subgroup `H` and `E = L ^ H`, the residue
degree of `Q ∩ 𝓞 E` over `𝓞 K` times the size of the intersection of `H` with the decomposition
group is the residue degree of `Q` itself.  Stated as a product, so no natural-number division is
truncated. -/
theorem inertiaDeg_under_fixedField_mul_card_inf (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (H : Subgroup (L ≃ₐ[K] L)) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K)
        * Nat.card ((MulAction.stabilizer (L ≃ₐ[K] L) Q ⊓ H : Subgroup (L ≃ₐ[K] L)))
      = Q.inertiaDeg (𝓞 K) := by
  let E := fixedField H
  have : IsScalarTower K ↥E L := E.isScalarTower_mid'
  have : IsGalois ↥E L := IsGalois.of_fixed_field L H
  have : Algebra.IsUnramifiedAt (𝓞 ↥E) Q := Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 K) Q
  have htower : Q.inertiaDeg (𝓞 K)
      = (Q.under (𝓞 ↥E)).inertiaDeg (𝓞 K) * Q.inertiaDeg (𝓞 ↥E) :=
    inertiaDeg_tower (Q.under (𝓞 ↥E)) Q
  rw [htower, ← card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt Q,
    card_stabilizer_fixedField_eq_card_inf Q H]

/-- **The residue degree is a relative index.**  For any subgroup `H` and `φ` a Frobenius at an
unramified `Q`, the residue degree below `L ^ H` is `Subgroup.relIndex`, Mathlib's name for the
index of `H ⊓ ⟨φ⟩` in `⟨φ⟩`. -/
theorem inertiaDeg_under_fixedField_eq_relIndex (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (H : Subgroup (L ≃ₐ[K] L)) {φ : L ≃ₐ[K] L}
    (hφ : IsArithFrobAt (𝓞 K) φ Q) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = H.relIndex (Subgroup.zpowers φ) := by
  have hmul := inertiaDeg_under_fixedField_mul_card_inf Q H
  rw [← zpowers_eq_stabilizer_of_isArithFrobAt Q hφ,
    ← orderOf_eq_inertiaDeg_of_isArithFrobAt Q hφ] at hmul
  have hidx := Subgroup.relIndex_inf_mul_relIndex ⊥ H (Subgroup.zpowers φ)
  simp only [Subgroup.relIndex_bot_left, bot_inf_eq] at hidx
  rw [inf_comm, Nat.card_zpowers φ, ← hmul, mul_comm] at hidx
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hidx.symm



/-- **Residue degree one is membership.**  The prime below `Q` in `L ^ H` has residue degree one
over `𝓞 K` exactly when a Frobenius at `Q` lies in `H`. -/
-- Deliberately not `@[simp]`: `φ` occurs only in the hypothesis `hφ`, never in the left-hand
-- side, so `simp` cannot infer it and the rule would never fire. The simp-NF linter rejects
-- the attribute.
theorem inertiaDeg_under_fixedField_eq_one_iff (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (H : Subgroup (L ≃ₐ[K] L)) {φ : L ≃ₐ[K] L}
    (hφ : IsArithFrobAt (𝓞 K) φ Q) :
    (Q.under (𝓞 ↥(fixedField H))).inertiaDeg (𝓞 K) = 1 ↔ φ ∈ H := by
  rw [inertiaDeg_under_fixedField_eq_relIndex Q H hφ, Subgroup.relIndex_eq_one,
    Subgroup.zpowers_le]

/-- **The prime below `Q` in the fixed field of a Frobenius at `Q` has degree one.**  The case
`H = ⟨σ⟩` with `σ` itself the Frobenius, where membership is automatic. -/
theorem inertiaDeg_under_fixedField_eq_one_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 ↥(fixedField (Subgroup.zpowers σ)))).inertiaDeg (𝓞 K) = 1 :=
  (inertiaDeg_under_fixedField_eq_one_iff Q (Subgroup.zpowers σ) hσ).2 (Subgroup.mem_zpowers σ)

end Ideal
