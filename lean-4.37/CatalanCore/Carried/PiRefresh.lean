/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
@[expose] public section
/-!
Generalized from TauCeti/MeasureTheory/Constructions/Pi.lean,
measurePreserving_update_prod_pi: the replacement law may differ from the old
probability coordinate. The measurable-box proof is retained, with the target
coordinate law updated.  no TauCeti imports.
-/
namespace CatalanCore.Carried.Pi
open Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

theorem measurePreserving_update_replace {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (i : I) [IsProbabilityMeasure (μ i)]
    (ν : Measure (X i)) [SigmaFinite ν] :
    MeasurePreserving (fun q : (∀ j, X j) × X i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod ν) (Measure.pi (Function.update μ i ν)) := by
  haveI (j : I) : SigmaFinite ((Function.update μ i ν) j) := by
    by_cases hj : j=i
    · subst j; simpa only [Function.update_self] using (inferInstance : SigmaFinite ν)
    · simpa only [Function.update_of_ne hj] using (inferInstance : SigmaFinite (μ j))
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (∀ j, X j) × X i => Function.update q.1 i q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j=i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1,h2⟩ j
      by_cases hj : j=i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j => (Function.update μ i ν) j (s j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ j (Function.update s i Set.univ j)) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, μ j (Function.update s i Set.univ j) =
      ∏ j ∈ Finset.univ.erase i, (Function.update μ i ν) j (s j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  simp [mul_comm]

#print axioms measurePreserving_update_replace
end CatalanCore.Carried.Pi

