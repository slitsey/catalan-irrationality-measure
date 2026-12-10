/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.Algebra.Order.Ring.Units
public import CatalanCore.Carried.Chebotarev.GroupTheory.QuotientGroup.KerEquiv
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.SignApproximation
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Units.Signature.Basic

set_option autoImplicit true

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K]

/-- **The total sign homomorphism of a number field**: the signs of a field unit of `K` at all of
the real places at once, valued in the product of copies of `ℤˣ` indexed by those places.

It is `NumberField.fieldUnitSignature` with each component read through the sign isomorphism
`Units.signEquiv`, so it carries exactly the same information.

The domain is `Kˣ` rather than `K`, so that every value really is a sign: a formulation on `K`
would have to invent a sign for `0`. -/
noncomputable def signHom : Kˣ →* ({w : InfinitePlace K // w.IsReal} → ℤˣ) :=
  (MulEquiv.piCongrRight fun _ : {w : InfinitePlace K // w.IsReal} =>
    Units.signEquiv ℝ).toMonoidHom.comp fieldUnitSignature

/-- Componentwise evaluation of the total sign homomorphism. -/
@[simp] theorem signHom_apply (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    signHom x w = Units.signEquiv ℝ (fieldUnitSignature x w) := (rfl)

/-- **A sign is `1` exactly at a positive element.** -/
theorem signHom_apply_eq_one_iff (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    signHom x w = 1 ↔ 0 < embedding_of_isReal w.property (x : K) := by
  rw [signHom_apply, fieldUnitSignature_apply, Units.signEquiv_mk_eq_one_iff]
  simp

/-- **A sign is `-1` exactly at a negative element.** -/
theorem signHom_apply_eq_neg_one_iff (x : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    signHom x w = -1 ↔ embedding_of_isReal w.property (x : K) < 0 := by
  rw [signHom_apply, fieldUnitSignature_apply, Units.signEquiv_mk_eq_neg_one_iff]
  simp

/-- **The kernel of the total sign homomorphism is the totally positive elements.** -/
@[simp] theorem signHom_eq_one_iff (x : Kˣ) : signHom x = 1 ↔ IsTotallyPositive (x : K) := by
  rw [← fieldUnitSignature_eq_one_iff, funext_iff, funext_iff]
  exact forall_congr' fun w => by
    rw [Pi.one_apply, Pi.one_apply, signHom_apply,
      map_eq_one_iff _ (Units.signEquiv ℝ).injective]


end TauCeti.GlobalNumberFields
