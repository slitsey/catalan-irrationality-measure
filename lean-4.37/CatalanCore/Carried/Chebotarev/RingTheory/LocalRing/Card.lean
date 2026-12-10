/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

-- `IsLocalRing.ResidueField` occurs in the statements below.
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Quotient.Card
import CatalanCore.Carried.Chebotarev.RingTheory.LocalRing.ResidueField.Quotient

set_option autoImplicit true

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The arithmetic shared by the two counts: if a finite set of size `r = q · m` splits into a
part of size `u` and a part of size `m`, then `q · u = r · (q - 1)`. -/
private theorem mul_eq_of_add_eq {q u m r : ℕ} (hr : r = m * q) (h : u + m = r) :
    q * u = r * (q - 1) := by
  have h' : q * u + r = q * r := by rw [hr, mul_comm m q, ← mul_add, h, hr, mul_comm m q]
  rw [Nat.mul_sub_one, mul_comm r q]
  omega

variable (R) in
/-- The maximal ideal has index `q` in `R`: `#R = #𝔪 · q`, as `R ⧸ 𝔪` is the residue field
(`TauCeti.quotientEquivResidueField`). -/
theorem card_eq_card_maximalIdeal_mul_card_residueField :
    Nat.card R = Nat.card (maximalIdeal R) * Nat.card (ResidueField R) := by
  rw [Submodule.card_eq_card_quotient_mul_card (maximalIdeal R),
    Nat.card_congr (quotientEquivResidueField (maximalIdeal.isMaximal R)).toEquiv]

variable (R) [Finite R]

/-- **The units of a finite local ring**: `q · #Rˣ = #R · (q - 1)`, where `q` is the size of the
residue field. The units are the complement of the maximal ideal, which has index `q`. -/
theorem card_residueField_mul_card_units :
    Nat.card (ResidueField R) * Nat.card Rˣ =
      Nat.card R * (Nat.card (ResidueField R) - 1) := by
  refine mul_eq_of_add_eq (m := Nat.card (maximalIdeal R))
    (card_eq_card_maximalIdeal_mul_card_residueField R) ?_
  classical
  rw [Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ notMem_maximalIdeal.symm)), add_comm, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl fun x : R ↦ x ∈ maximalIdeal R)]


end TauCeti.IsLocalRing
