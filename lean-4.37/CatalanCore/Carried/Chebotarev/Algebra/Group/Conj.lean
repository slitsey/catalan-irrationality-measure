/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import CatalanCore.Carried.Chebotarev.GroupTheory.OrderOfElement.Basic

set_option autoImplicit true

public section

namespace TauCeti

variable {G : Type*} [Group G]

/-- Conjugacy is inherited by inverses in both directions.

Not `@[simp]`: Mathlib's `isConj_iff` is itself `simp`, so the left-hand side simplifies to
`∃ c, c * x⁻¹ * c⁻¹ = y⁻¹` and the simp normal form linter rejects the pair. -/
theorem isConj_inv_iff {x y : G} : IsConj x⁻¹ y⁻¹ ↔ IsConj x y := by
  simp only [IsConj, SemiconjBy.inv_right_iff]

/-- **Inversion of conjugacy classes.** Inversion of the group respects conjugacy, so it descends
to the conjugacy classes; there it is an involution, because it is one on the group. -/
instance instInvolutiveInvConjClasses : InvolutiveInv (ConjClasses G) where
  inv := Quotient.lift (fun g => ConjClasses.mk g⁻¹) fun _ _ h =>
    ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_inv_iff.mpr h)
  inv_inv C := by
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    exact congrArg ConjClasses.mk (inv_inv g)

end TauCeti

namespace IsConj


end IsConj

namespace ConjClasses

variable {G : Type*} [Group G]








/-- **The size of a conjugacy class is the index of the centralizer of any of its members.** The
class is the orbit of `g` under the conjugation action and the centralizer is the stabilizer, so
this is the orbit-stabilizer theorem. -/
theorem ncard_carrier_mk (g : G) :
    (ConjClasses.mk g).carrier.ncard = (Subgroup.centralizer {g}).index := by
  rw [← ConjAct.orbit_eq_carrier_conjClasses, ← MulAction.index_stabilizer,
    Subgroup.centralizer_eq_comap_stabilizer]
  exact ((MulAction.stabilizer (ConjAct G) g).index_comap_of_surjective
    (f := ConjAct.toConjAct.toMonoidHom) ConjAct.toConjAct.surjective).symm

/-- **The conjugacy class of a central element is a single point**: nothing moves it. -/
@[simp]
theorem ncard_carrier_mk_of_mem_center {M : Type*} [Monoid M] {g : M}
    (hg : g ∈ Submonoid.center M) : (ConjClasses.mk g).carrier.ncard = 1 := by
  refine Set.ncard_eq_one.mpr ⟨g, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_carrier_mk, ?_⟩⟩
  intro x hx
  exact (mk_eq_mk_iff_isConj.mp (mem_carrier_iff_mk_eq.mp hx)).eq_of_right_mem_center hg

/-- **The size of a conjugacy class is the index of the centralizer of any of its members**, in
`Nat.card` form.

Not `@[simp]`: Mathlib's `Nat.card_coe_set_eq` is itself `simp`, so the left-hand side simplifies
to `(ConjClasses.mk g).carrier.ncard` and the simp normal form linter rejects the pair; that
normalized form is `ConjClasses.ncard_carrier_mk`. -/
theorem card_carrier_mk (g : G) :
    Nat.card (ConjClasses.mk g).carrier = (Subgroup.centralizer {g}).index := by
  rw [Nat.card_coe_set_eq, ncard_carrier_mk]







end ConjClasses

namespace TauCeti

variable {G : Type*} [Group G]



end TauCeti

/-! ### The size of a class against the order of a member -/

namespace ConjClasses

/-- **The size of a conjugacy class times the order of a member divides the order of the group.**

For a *finite* group this is what makes `Nat.card G / (Nat.card C.carrier * orderOf σ)` an exact
ratio rather than a truncated division, which
`card_div_card_carrier_mul_orderOf_eq_card_centralizer_div_orderOf` then evaluates. No finiteness
is assumed here: for an infinite group `Nat.card G` is `0`, and every natural number divides `0`. -/
theorem card_carrier_mul_orderOf_dvd {G : Type*} [Group G] (C : ConjClasses G) (σ : G)
    (hσ : σ ∈ C.carrier) :
    Nat.card C.carrier * orderOf σ ∣ Nat.card G := by
  rw [mem_carrier_iff_mk_eq] at hσ
  subst hσ
  obtain ⟨k, hk⟩ := (Subgroup.centralizer {σ}).orderOf_dvd_natCard
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  exact ⟨k, by rw [card_carrier_mk, mul_assoc, ← hk, Subgroup.index_mul_card]⟩

/-- **That quotient is positive.** For a finite group the class size times the order of a member
divides the group order and both are positive, so the ratio `Nat.card G / (#C.carrier * orderOf σ)`
is a positive natural number rather than a truncation to zero.

Finiteness is needed, and not only for convenience: for an infinite `G` every one of
`Nat.card G`, `Nat.card C.carrier` and `orderOf σ` may be `0`, and the quotient is then `0 / 0`. -/
theorem card_div_card_carrier_mul_orderOf_pos {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) (σ : G) (hσ : σ ∈ C.carrier) :
    0 < Nat.card G / (Nat.card C.carrier * orderOf σ) :=
  have : Nonempty C.carrier := ⟨⟨σ, hσ⟩⟩
  Nat.div_pos (Nat.le_of_dvd Nat.card_pos (C.card_carrier_mul_orderOf_dvd σ hσ))
    (Nat.mul_pos Nat.card_pos (orderOf_pos σ))


/-- **Dividing `1 / orderOf σ` by that quotient leaves `#C / #G`.** Since
`#C.carrier * orderOf σ` divides `#G`, the quotient casts to the exact ratio, and in a division
semiring of characteristic zero
`(1 / orderOf σ) / (#G / (#C.carrier * orderOf σ)) = #C.carrier / #G`.
For infinite groups both sides vanish because `Nat.card G = 0`. -/
theorem one_div_orderOf_div_card_div_card_carrier_mul_orderOf {G : Type*} [Group G]
    {K : Type*} [DivisionSemiring K] [CharZero K] (C : ConjClasses G) (σ : G)
    (hσ : σ ∈ C.carrier) :
    (1 / orderOf σ : K) / ((Nat.card G / (Nat.card C.carrier * orderOf σ) : ℕ) : K) =
      Nat.card C.carrier / Nat.card G := by
  cases finite_or_infinite G with
  | inl h =>
      have : Nonempty C.carrier := ⟨⟨σ, hσ⟩⟩
      have hC : (Nat.card C.carrier : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hord : (orderOf σ : K) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos σ).ne'
      rw [Nat.cast_div (C.card_carrier_mul_orderOf_dvd σ hσ)
        (by push_cast; exact mul_ne_zero hC hord)]
      push_cast
      -- Natural-number casts commute, so `orderOf σ` cancels without commutativity of `K`.
      rw [div_div_eq_mul_div, (Nat.cast_commute (Nat.card C.carrier) (orderOf σ : K)).eq, one_div,
        inv_mul_cancel_left₀ hord]
  | inr h => simp [Nat.card_eq_zero_of_infinite]


variable {M : Type*} [Monoid M]

/-- **The `j`-th power of a conjugacy class.** Powering respects conjugacy (`IsConj.pow`), so it
descends to the conjugacy classes of a monoid: `C.pow j` is the class of the `j`-th powers of the
members of `C`. The `Pow` instance below spells it `C ^ j`, which is the form every lemma here
is stated in. -/
def pow (C : ConjClasses M) (j : ℕ) : ConjClasses M :=
  Quotient.map (· ^ j) (fun _ _ h ↦ IsConj.pow j h) C

instance instPowNat : Pow (ConjClasses M) ℕ :=
  ⟨pow⟩

/-- The `j`-th power of the class of `a` is the class of `a ^ j`. -/
@[simp]
theorem mk_pow (a : M) (j : ℕ) : ConjClasses.mk a ^ j = ConjClasses.mk (a ^ j) := by
  -- `pow` is sealed, so this is no longer `rfl`: a theorem exported from this module may only
  -- unfold exposed definitions. Go through `pow`'s equation lemma, after which the statement is
  -- exactly `Quotient`'s computation rule for `Quotient.map`.
  change pow (ConjClasses.mk a) j = ConjClasses.mk (a ^ j)
  rw [pow]
  exact Quotient.map_mk _ _ _



/-- The first power of a conjugacy class is the class itself. -/
@[simp]
theorem pow_one (C : ConjClasses M) : C ^ 1 = C := by
  obtain ⟨a, rfl⟩ := exists_rep C
  rw [mk_pow, _root_.pow_one]


/-- The image of the class of `a` under `ConjClasses.map f` is the class of `f a`. -/
-- Mathlib defines `ConjClasses.map` as a `Quotient.lift` and provides no computation rule for it,
-- so this reduction is stated here once and every naturality statement below rewrites with it.
@[simp]
theorem map_mk {N : Type*} [Monoid N] (f : M →* N) (a : M) :
    map f (ConjClasses.mk a) = ConjClasses.mk (f a) := rfl


end ConjClasses

namespace MulEquiv

variable {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]









end MulEquiv

namespace ConjClasses

variable {M : Type*} [Monoid M]

/-- Powering a conjugacy class is natural in the monoid. -/
@[simp]
theorem map_pow {N : Type*} [Monoid N] (f : M →* N) (C : ConjClasses M) (j : ℕ) :
    map f (C ^ j) = map f C ^ j := by
  obtain ⟨a, rfl⟩ := exists_rep C
  -- Every reduction here is named rather than left to definitional unfolding: `map_mk` computes
  -- the map on representatives, after which `mk_pow` handles both powers and `map_pow` finishes
  -- in `N`.
  rw [mk_pow, map_mk, map_mk, mk_pow, _root_.map_pow]

end ConjClasses

namespace MulEquiv

variable {M N : Type*} [Monoid M] [Monoid N]



end MulEquiv

namespace ConjClasses

variable {M : Type*} [Monoid M]



end ConjClasses

namespace TauCeti

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- An automorphism acts on conjugacy classes by mapping representatives. -/
instance instMulActionMulAutConjClasses : MulAction (MulAut G) (ConjClasses G) where
  smul φ c := ConjClasses.map φ.toMonoidHom c
  one_smul c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    -- Expose the action being constructed, so the representative formula applies.
    change ConjClasses.map (1 : MulAut G).toMonoidHom (ConjClasses.mk x) =
      ConjClasses.mk x
    rw [ConjClasses.map_mk]
    simp
  mul_smul φ ψ c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    -- Expose the action being constructed and multiplication in `MulAut`.
    change ConjClasses.map (φ * ψ).toMonoidHom (ConjClasses.mk x) =
      ConjClasses.map φ.toMonoidHom
        (ConjClasses.map ψ.toMonoidHom (ConjClasses.mk x))
    simp only [ConjClasses.map_mk]
    exact congrArg ConjClasses.mk (MulAut.mul_apply G φ ψ x)

end Monoid

end TauCeti

namespace MulAut

variable {G : Type*}

section Monoid

variable [Monoid G]




end Monoid

variable [Group G]


end MulAut

namespace TauCeti

variable {G : Type*} [Group G]


end TauCeti
