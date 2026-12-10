/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.Chebotarev.PrimeCounting.VonMangoldt

set_option autoImplicit true

public section

namespace NumberField.Chebotarev

open Filter TauCeti
open scoped Asymptotics NumberField
open IsDedekindDomain (HeightOneSpectrum)

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [IsGalois K L]
  [IsGalois K M]

open scoped Classical in
/-- **The Frobenius weights over a class add up to its own weight.** For a tower `K ⊆ M ⊆ L` with
both `L / K` and `M / K` Galois and a conjugacy class `C` of `Gal(M/K)`, the powered Frobenius
weights at a prime power `𝔭 ^ j` of the classes of `Gal(L/K)` restricting to `C` add up to the
powered Frobenius weight of `C`, provided `𝔭` is unramified in `L`; if `𝔭` ramifies in `L` they add
up to `0`, whatever the weight of `C` is.

At most one summand is ever nonzero, namely the one indexed by the `j`-th power of the Artin class
of `𝔭` in `L / K`; restriction carries it to the `j`-th power of the Artin class of `𝔭` in
`M / K`. -/
theorem sum_frobeniusPrimePowerWeight_map_restrictNormalHom (C : ConjClasses (M ≃ₐ[K] M))
    (A : IdealPrimePower K) :
    ∑ D ∈ {D : ConjClasses (L ≃ₐ[K] L) |
        ConjClasses.map (AlgEquiv.restrictNormalHom M) D = C},
        frobeniusPrimePowerWeight K L D A =
      {B : IdealPrimePower K | primePowerBase B ∉ ramifiedPrimes K L}.indicator
        (frobeniusPrimePowerWeight K M C) A := by
  by_cases hA : primePowerBase A ∈ ramifiedPrimes K L
  · -- Every class of `Gal(L/K)` needs an unramifiedness witness in `L`, so all summands vanish.
    rw [Set.indicator_of_notMem (by simpa using hA)]
    refine Finset.sum_eq_zero fun D _ ↦ frobeniusPrimePowerWeight_of_notMem ?_
    intro h
    obtain ⟨hur, -⟩ := mem_frobeniusPrimePowerSet_iff.mp h
    exact (mem_ramifiedPrimes_iff _).mp hA hur
  · rw [Set.indicator_of_mem (by simpa using hA)]
    have hurL := not_not.mp ((mem_ramifiedPrimes_iff _).not.mp hA)
    have hurM := not_not.mp ((mem_ramifiedPrimes_iff (L := M) _).not.mp
      fun h ↦ hA (ramifiedPrimes_subset_ramifiedPrimes h))
    -- The unique class of `Gal(L/K)` that can contribute, and its restriction.
    set D₀ := artinSymbol (primePowerBase A).asIdeal hurL ^ primePowerExponent A with hD₀def
    have hmap : ConjClasses.map (AlgEquiv.restrictNormalHom M) D₀ =
        artinSymbol (primePowerBase A).asIdeal hurM ^ primePowerExponent A := by
      rw [hD₀def, ConjClasses.map_pow, artinSymbol_map_restrictNormalHom]
    -- Membership in the upper fibre of `D` pins `D` down to `D₀`.
    have hmem : ∀ D : ConjClasses (L ≃ₐ[K] L),
        A ∈ frobeniusPrimePowerSet K L D ↔ D = D₀ := fun D ↦ by
      rw [mem_frobeniusPrimePowerSet_iff_artinSymbol_pow_eq hurL D, hD₀def, eq_comm]
    by_cases hC : ConjClasses.map (AlgEquiv.restrictNormalHom M) D₀ = C
    · have hD₀ : D₀ ∈ ({D : ConjClasses (L ≃ₐ[K] L) |
          ConjClasses.map (AlgEquiv.restrictNormalHom M) D = C} : Finset _) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
      rw [Finset.sum_eq_single_of_mem D₀ hD₀
        (fun D _ hD ↦ frobeniusPrimePowerWeight_of_notMem (fun h ↦ hD ((hmem D).mp h))),
        frobeniusPrimePowerWeight_of_mem ((hmem D₀).mpr rfl),
        frobeniusPrimePowerWeight_of_artinSymbol_pow_eq hurM (hmap.symm.trans hC)]
    · rw [Finset.sum_eq_zero fun D hD ↦ frobeniusPrimePowerWeight_of_notMem fun h ↦
        hC ((hmem D).mp h ▸ (Finset.mem_filter.mp hD).2)]
      refine (frobeniusPrimePowerWeight_of_notMem fun h ↦ hC ?_).symm
      rw [hmap]
      exact (mem_frobeniusPrimePowerSet_iff_artinSymbol_pow_eq hurM C).mp h

open scoped Classical in
/-- **Distinct classes over `C` give a lower bound for its Frobenius `ψ`.** For a tower
`K ⊆ M ⊆ L` with both `L / K` and `M / K` Galois, the Frobenius `ψ` functions of a finite family of
distinct conjugacy classes of `Gal(L/K)`, each restricting to `C`, add up to at most the Frobenius
`ψ` function of `C`.

This is the form the cyclotomic crossing uses: the tagged classes over an auxiliary compositum are
distinct and all restrict to the class being counted, so their weighted contributions add. -/
theorem sum_frobeniusPsi_le_frobeniusPsi (C : ConjClasses (M ≃ₐ[K] M))
    (S : Finset (ConjClasses (L ≃ₐ[K] L)))
    (hS : ∀ D ∈ S, ConjClasses.map (AlgEquiv.restrictNormalHom M) D = C) (x : ℝ) :
    ∑ D ∈ S, frobeniusPsi K L D x ≤ frobeniusPsi K M C x := by
  calc ∑ D ∈ S, frobeniusPsi K L D x
      ≤ ∑ D ∈ {D : ConjClasses (L ≃ₐ[K] L) |
          ConjClasses.map (AlgEquiv.restrictNormalHom M) D = C}, frobeniusPsi K L D x :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun D hD ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS D hD⟩)
          fun D _ _ ↦ frobeniusPsi_nonneg D x
    _ ≤ frobeniusPsi K M C x := by
        simp only [frobeniusPsi_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun A _ ↦ ?_
        rw [sum_frobeniusPrimePowerWeight_map_restrictNormalHom C A]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl)
          fun _ ↦ frobeniusPrimePowerWeight_nonneg C A



end NumberField.Chebotarev
