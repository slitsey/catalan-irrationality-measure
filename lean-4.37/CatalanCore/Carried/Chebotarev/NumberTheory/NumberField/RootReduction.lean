/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.NumberField.Basic

set_option autoImplicit true

public section

open Polynomial
open scoped NumberField

namespace TauCeti.NumberField

variable {M : Type*} [Field M] [CharZero M] {f : ℤ[X]}

/-- The two ways of viewing an integer polynomial over a field of characteristic zero agree. -/
private theorem map_map_intCast_rat (f : ℤ[X]) :
    (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M) =
      (f.map (algebraMap ℤ (𝓞 M))).map (algebraMap (𝓞 M) M) := by
  simp only [Polynomial.map_map]
  congr 1
  exact RingHom.ext_int _ _

/-- The roots of a monic integer polynomial `f` which splits in `M` are algebraic integers: there is
a multiset `t` in `𝓞 M` with `f = ∏ (X - a)` over `a ∈ t` in `(𝓞 M)[X]` and whose image in `M` is
the multiset of roots of `f` in `M`. -/
theorem exists_multiset_map_algebraMap_eq_roots (hf : f.Monic)
    (hsplit : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits) :
    ∃ t : Multiset (𝓞 M), t.map (algebraMap (𝓞 M) M) =
        ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).roots ∧
      f.map (algebraMap ℤ (𝓞 M)) = (t.map fun a => X - C a).prod := by
  classical
  set fM := (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M) with hfM
  -- Along the tower `ℤ → ℚ → M`, being a root of `f` over `ℚ` is being a root of `f` itself.
  have hint : ∀ x ∈ fM.roots, IsIntegral ℤ x := fun x hx =>
    ⟨f, hf, by
      rw [← aeval_def, ← aeval_map_algebraMap (A := ℚ), algebraMap_int_eq, ← eval_map_algebraMap]
      exact (mem_roots'.mp hx).2⟩
  obtain ⟨t, ht⟩ : ∃ t : Multiset (𝓞 M), t.map (algebraMap (𝓞 M) M) = fM.roots :=
    ⟨fM.roots.attach.map fun x => IsIntegralClosure.mk' (𝓞 M) x.val (hint x.val x.property), by
      simp [Multiset.map_map, IsIntegralClosure.algebraMap_mk']⟩
  refine ⟨t, ht, ?_⟩
  refine Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective (𝓞 M) M) ?_
  rw [← map_map_intCast_rat, ← hfM, hsplit.eq_prod_roots_of_monic ((hf.map _).map _), ← ht]
  simp [Polynomial.map_multiset_prod, Multiset.map_map]

/-- **Reducing the roots of `f` along a ring homomorphism.** Let `f` be monic, split in `M`, and
separable over a commutative ring `R`, and let `ρ : 𝓞 M →+* k` be a ring homomorphism to a domain
`k` over `R`. Then `f` splits in `k`, and reduction along `ρ` is a bijection from the roots of `f`
in `M` onto the roots of `f` in `k`. -/
theorem splits_and_exists_rootSet_equiv_of_separable_map (hf : f.Monic)
    {R : Type*} [CommRing R] (hsep : (f.map (Int.castRingHom R)).Separable)
    (hsplit : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits)
    {k : Type*} [CommRing k] [IsDomain k] [Algebra R k] (ρ : 𝓞 M →+* k) :
    ((f.map (Int.castRingHom R)).map (algebraMap R k)).Splits ∧
      ∃ e : (f.map (Int.castRingHom ℚ)).rootSet M ≃ (f.map (Int.castRingHom R)).rootSet k,
        ∀ (x : (f.map (Int.castRingHom ℚ)).rootSet M) (y : 𝓞 M),
          algebraMap (𝓞 M) M y = x → (e x : k) = ρ y := by
  classical
  obtain ⟨t, ht, hfO⟩ := exists_multiset_map_algebraMap_eq_roots hf hsplit
  -- Reducing, `f` over `k` is the product of the `X - ρ a` over `a ∈ t`.
  have hk : (f.map (Int.castRingHom R)).map (algebraMap R k) =
      ((t.map ρ).map fun a => X - C a).prod := by
    rw [Polynomial.map_map,
      RingHom.ext_int ((algebraMap R k).comp (Int.castRingHom R))
        (ρ.comp (algebraMap ℤ (𝓞 M))),
      ← Polynomial.map_map, hfO]
    simp [Polynomial.map_multiset_prod, Multiset.map_map]
  have hroots : ((f.map (Int.castRingHom R)).map (algebraMap R k)).roots = t.map ρ := by
    rw [hk, roots_multiset_prod_X_sub_C]
  -- `f` is separable over `R`, so the reductions of the roots are distinct.
  have hnodup : (t.map ρ).Nodup := hroots ▸ nodup_roots hsep.map
  have hmem : ∀ x, x ∈ (f.map (Int.castRingHom ℚ)).rootSet M ↔
      ∃ a ∈ t, algebraMap (𝓞 M) M a = x := fun x => by
    rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, ← ht,
      Multiset.mem_map]
  have hmemk : ∀ z, z ∈ (f.map (Int.castRingHom R)).rootSet k ↔ z ∈ t.map ρ :=
    fun z => by rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, aroots_def, hroots]
  -- Reduction of a root, as a map of root sets.
  let red (x : (f.map (Int.castRingHom ℚ)).rootSet M) :
      (f.map (Int.castRingHom R)).rootSet k :=
    ⟨ρ ((hmem x).mp x.property).choose,
      (hmemk _).mpr (Multiset.mem_map_of_mem _ ((hmem x).mp x.property).choose_spec.1)⟩
  have hred (x : (f.map (Int.castRingHom ℚ)).rootSet M) (y : 𝓞 M)
      (hy : algebraMap (𝓞 M) M y = x) : (red x : k) = ρ y := by
    obtain rfl : ((hmem x).mp x.property).choose = y :=
      FaithfulSMul.algebraMap_injective (𝓞 M) M (((hmem x).mp x.property).choose_spec.2.trans
          hy.symm)
    rfl
  have hbij : Function.Bijective red := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => ?_, fun z => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (hmem x).mp hx
      obtain ⟨b, hb, rfl⟩ := (hmem y).mp hy
      rw [Subtype.ext_iff, hred _ a rfl, hred _ b rfl] at hxy
      obtain rfl := Multiset.inj_on_of_nodup_map hnodup a ha b hb hxy
      rfl
    · obtain ⟨a, ha, hz⟩ := Multiset.mem_map.mp ((hmemk z).mp z.property)
      refine ⟨⟨_, (hmem _).mpr ⟨a, ha, rfl⟩⟩, Subtype.ext ?_⟩
      rw [hred _ a rfl, hz]
  refine ⟨hk ▸ Splits.multisetProd fun g hg => ?_, Equiv.ofBijective red hbij, hred⟩
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hg
  exact Splits.X_sub_C a

end TauCeti.NumberField
