/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.FieldTheory.Finite.MinpolyOrbit
public import CatalanCore.Carried.Chebotarev.FieldTheory.GaloisGroups.Orbits
public import CatalanCore.Carried.Chebotarev.GroupTheory.Perm.Partition

set_option autoImplicit true

public section

open Polynomial MulAction

namespace TauCeti

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F] {g : F[X]} (E : Type*) [Field E] [Algebra F E]
  [Algebra.IsAlgebraic F E] [Fact ((g.map (algebraMap F E)).Splits)]




omit [Fact ((g.map (algebraMap F E)).Splits)] in
/-- The orbits of a permutation of the roots of `g` that acts as the `q`-th power map are the
fibres of the minimal polynomial. -/
private theorem sameCycle_iff_minpoly_eq {π : Equiv.Perm (g.rootSet E)}
    (hπ : ∀ x, (π x : E) = (x : E) ^ Fintype.card F) (x y : g.rootSet E) :
    π.SameCycle x y ↔ minpoly F (x : E) = minpoly F (y : E) := by
  have hpow (n : ℕ) (z : g.rootSet E) : ((π ^ n) z : E) = (z : E) ^ (Fintype.card F ^ n) := by
    induction n generalizing z with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hπ, ih, ← pow_mul, pow_succ', mul_comm]
  rw [eq_comm, ← mem_orbit_iff_minpoly_eq F, mem_orbit_iff_exists_pow_card_pow]
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => ⟨n, Subtype.ext (by simpa [hpow] using hn)⟩⟩
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨n, (hpow n x).symm⟩

open scoped Classical in
/-- **The cycle type of the Frobenius on the roots of a squarefree polynomial is its
factorization type.** Let `g` be a squarefree polynomial over a finite field `F` with `q`
elements, split in an algebraic extension `E`. A permutation of the roots of `g` in `E` that acts
as the `q`-th power map has, counting fixed points, cycle lengths the degrees of the monic
irreducible factors of `g`. -/
theorem fullCycleType_eq_map_natDegree_normalizedFactors (hg : Squarefree g)
    (π : Equiv.Perm (g.rootSet E))
    (hπ : ∀ x, (π x : E) = (x : E) ^ Fintype.card F) :
    π.fullCycleType = (UniqueFactorizationMonoid.normalizedFactors g).map natDegree := by
  have hg0 : g ≠ 0 := hg.ne_zero
  rw [Equiv.Perm.fullCycleType_eq_map_card_filter π (fun x => minpoly F (x : E))
    (sameCycle_iff_minpoly_eq E hπ)]
  have himage :
      @Finset.image (g.rootSet E) F[X] (fun a b => Classical.propDecidable (a = b))
          (fun x => minpoly F (x : E)) Finset.univ
        = (UniqueFactorizationMonoid.normalizedFactors g).toFinset := by
    ext φ
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hg0,
      @Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b))]
    refine ⟨?_, fun hφ => ?_⟩
    · rintro ⟨x, -, rfl⟩
      have hint : IsIntegral F (x : E) := (isAlgebraic_of_mem_rootSet x.property).isIntegral
      exact ⟨minpoly.irreducible hint, minpoly.monic hint,
        minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.property)⟩
    · obtain ⟨x, hx⟩ := exists_mem_rootSet_minpoly_eq E hg0 ⟨φ, hφ⟩
      exact ⟨x, Finset.mem_univ _, hx⟩
  rw [himage, Multiset.toFinset_val,
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg0).mp hg).dedup]
  refine Multiset.map_congr rfl fun φ hφ => ?_
  obtain ⟨x, hx⟩ := exists_mem_rootSet_minpoly_eq E hg0
    ⟨φ, (Polynomial.mem_normalizedFactors_iff hg0).mp hφ⟩
  replace hx : minpoly F (x : E) = φ := hx
  have hint : IsIntegral F (x : E) := (isAlgebraic_of_mem_rootSet x.property).isIntegral
  have hsep : (minpoly F (x : E)).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  rw [← hx, ← TauCeti.natCard_orbit_eq_natDegree_minpoly E x hsep, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun y => (TauCeti.mem_orbit_iff_minpoly_eq E).symm)

end FiniteField

end TauCeti
