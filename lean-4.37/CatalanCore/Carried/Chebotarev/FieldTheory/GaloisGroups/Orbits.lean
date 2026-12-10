/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import CatalanCore.Carried.Chebotarev.RingTheory.Polynomial.Factors
import CatalanCore.Carried.Chebotarev.GroupTheory.Perm.Partition

set_option autoImplicit true

public section

open Polynomial

namespace TauCeti

universe u v w

variable {F : Type u} [Field F] {p : F[X]} (E : Type v) [Field E] [Algebra F E]
  [Fact ((p.map (algebraMap F E)).Splits)]

/-! ## The minimal polynomial as an invariant of a root -/

/- The comparison proofs transport roots using Mathlib's `Polynomial.Gal.rootsEquivRootsAux`
and apply `Normal.minpoly_eq_iff_mem_orbit` in the splitting field. -/

-- The minimal polynomial is unchanged by the comparison map from the splitting field.
private theorem minpoly_rootsEquivRootsAux (z : p.rootSet p.SplittingField) :
    minpoly F ((Gal.rootsEquivRootsAux p E z : p.rootSet E) : E)
      = minpoly F (z : p.SplittingField) :=
  minpoly.algHom_eq (IsScalarTower.toAlgHom F p.SplittingField E)
    (algebraMap p.SplittingField E).injective _

-- The inverse form of `minpoly_rootsEquivRootsAux`.
private theorem minpoly_rootsEquivRootsAux_symm (x : p.rootSet E) :
    minpoly F (((Gal.rootsEquivRootsAux p E).symm x : p.rootSet p.SplittingField) :
      p.SplittingField) = minpoly F (x : E) := by
  conv_rhs => rw [← Equiv.apply_symm_apply (Gal.rootsEquivRootsAux p E) x]
  exact (minpoly_rootsEquivRootsAux E _).symm




/-- Two roots of `p` lie in the same Galois orbit exactly when their minimal polynomials over the
base field agree. -/
@[simp]
theorem mem_orbit_iff_minpoly_eq {x y : p.rootSet E} :
    x ∈ MulAction.orbit p.Gal y ↔ minpoly F (x : E) = minpoly F (y : E) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [← minpoly_rootsEquivRootsAux_symm E (g • y), ← minpoly_rootsEquivRootsAux_symm E y]
    have hg : (Gal.rootsEquivRootsAux p E).symm (g • y)
        = g • (Gal.rootsEquivRootsAux p E).symm y := by
      rw [Gal.smul_def, Equiv.symm_apply_apply]
    rw [hg]
    exact minpoly.algEquiv_eq g _
  · intro h
    rw [← minpoly_rootsEquivRootsAux_symm E x, ← minpoly_rootsEquivRootsAux_symm E y] at h
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit p.SplittingField).mp h
    exact ⟨g, (Gal.rootsEquivRootsAux p E).eq_symm_apply.mp (Subtype.ext hg)⟩

/-! ## The orbit of a root -/

/- The two descriptions of an orbit below use nothing about the action beyond its orbits being
the fibres of `minpoly F`, so they are proved once for an arbitrary action of `p.Gal` on a root
set and then applied twice: to `Polynomial.Gal.galAction` on a general splitting extension here,
and to `Polynomial.Gal.galActionAux` on the splitting field itself in the section on the action
inside the splitting field below. -/

-- The preimage description, from the minimal polynomial as an orbit invariant.
private theorem orbit_eq_preimage_rootSet_minpoly_aux {L : Type w} [Field L] [Algebra F L]
    [MulAction p.Gal (p.rootSet L)]
    (horbit : ∀ x y : p.rootSet L,
      x ∈ MulAction.orbit p.Gal y ↔ minpoly F (x : L) = minpoly F (y : L))
    (x : p.rootSet L) :
    MulAction.orbit p.Gal x = Subtype.val ⁻¹' (minpoly F (x : L)).rootSet L := by
  have hint : IsIntegral F (x : L) := (isAlgebraic_of_mem_rootSet x.property).isIntegral
  ext y
  rw [Set.mem_preimage, (minpoly.monic hint).mem_rootSet, horbit y x, eq_comm,
    minpoly.eq_iff_aeval_minpoly_eq_zero hint]

-- The image description, from the preimage one and `minpoly F x ∣ p`.
private theorem image_val_orbit_eq_rootSet_minpoly_aux {L : Type w} [Field L] [Algebra F L]
    [MulAction p.Gal (p.rootSet L)]
    (horbit : ∀ x y : p.rootSet L,
      x ∈ MulAction.orbit p.Gal y ↔ minpoly F (x : L) = minpoly F (y : L))
    (x : p.rootSet L) :
    Subtype.val '' MulAction.orbit p.Gal x = (minpoly F (x : L)).rootSet L := by
  have hdvd : minpoly F (x : L) ∣ p := minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.property)
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (orbit_eq_preimage_rootSet_minpoly_aux horbit x).le hy
  · have hzp : z ∈ p.rootSet L := mem_rootSet.mpr ⟨ne_zero_of_mem_rootSet x.property,
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (aeval_eq_zero_of_mem_rootSet hz)⟩
    exact ⟨⟨z, hzp⟩, (orbit_eq_preimage_rootSet_minpoly_aux horbit x).ge hz, rfl⟩


/-- Read inside the ambient field, the orbit of a root of `p` is exactly the root set of its
minimal polynomial. -/
@[simp]
theorem image_val_orbit_eq_rootSet_minpoly (x : p.rootSet E) :
    Subtype.val '' MulAction.orbit p.Gal x = (minpoly F (x : E)).rootSet E :=
  image_val_orbit_eq_rootSet_minpoly_aux (fun _ _ => mem_orbit_iff_minpoly_eq E) x

/-- When the minimal polynomial of a root is separable, its orbit has as many elements as the
degree of that minimal polynomial. -/
theorem natCard_orbit_eq_natDegree_minpoly (x : p.rootSet E)
    (hsep : (minpoly F (x : E)).Separable) :
    Nat.card (MulAction.orbit p.Gal x) = (minpoly F (x : E)).natDegree := by
  have hdvd : minpoly F (x : E) ∣ p := minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.property)
  have hsplits : ((minpoly F (x : E)).map (algebraMap F E)).Splits :=
    (Fact.out (p := ((p.map (algebraMap F E)).Splits))).of_dvd
      (by simpa using ne_zero_of_mem_rootSet x.property) (Polynomial.map_dvd _ hdvd)
  rw [Nat.card_congr (Equiv.Set.image _ _ Subtype.val_injective),
    image_val_orbit_eq_rootSet_minpoly, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hsep hsplits]

/-! ## Transitivity and irreducibility -/









/-- The Galois action on the splitting field commutes with the scalar action of the base field.

This is Mathlib's `AlgEquiv.apply_smulCommClass'` for
`p.SplittingField ≃ₐ[F] p.SplittingField`; `Polynomial.Gal p` is a distinct type carrying the
derived action, so the instance is transported here. -/
instance galSMulCommClass : SMulCommClass p.Gal F p.SplittingField :=
  inferInstanceAs (SMulCommClass (p.SplittingField ≃ₐ[F] p.SplittingField) F p.SplittingField)

/-- **`Polynomial.Gal p` is a Galois group for `L/F`**, where `L = p.SplittingField`: it acts
faithfully on `L` with fixed field `F`.

Mathlib's `IsGaloisGroup.of_isGalois` says this for `Gal(L/F)`, but `Polynomial.Gal p` is a
distinct type with its own action, so the instance is restated here; it is what makes the
`IsGaloisGroup` form of the Galois correspondence, and the fixed-field lemmas that come with it,
apply to the polynomial Galois group. -/
instance galIsGaloisGroup [IsGalois F p.SplittingField] :
    IsGaloisGroup p.Gal F p.SplittingField :=
  inferInstanceAs (IsGaloisGroup (p.SplittingField ≃ₐ[F] p.SplittingField) F p.SplittingField)














/-- Every monic irreducible factor of a nonzero `p` is the minimal polynomial of a root of `p`
in a splitting extension. -/
theorem exists_mem_rootSet_minpoly_eq (E : Type v) [CommRing E] [IsDomain E] [Algebra F E]
    [Fact ((p.map (algebraMap F E)).Splits)] (hp : p ≠ 0) (q : p.Factors) :
    ∃ x : p.rootSet E, minpoly F (x : E) = q := by
  have hsplits : ((q : F[X]).map (algebraMap F E)).Splits :=
    (Fact.out (p := ((p.map (algebraMap F E)).Splits))).of_dvd
      (by simpa using hp) (Polynomial.map_dvd _ q.dvd)
  obtain ⟨z, hz⟩ := hsplits.exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible q.irreducible).ne')
  have hzq : aeval z (q : F[X]) = 0 := by rwa [aeval_def, ← eval_map]
  refine ⟨⟨z, mem_rootSet.mpr ⟨hp, aeval_eq_zero_of_dvd_aeval_eq_zero q.dvd hzq⟩⟩, ?_⟩
  exact (minpoly.eq_of_irreducible_of_monic q.irreducible hzq q.monic).symm










end TauCeti
