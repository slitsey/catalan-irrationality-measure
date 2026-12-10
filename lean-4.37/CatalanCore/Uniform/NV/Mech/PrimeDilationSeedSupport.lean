module

public import CatalanCore.Uniform.NV.Mech.PrimeDilationSupportReduction
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace CatalanCore.Uniform

open Polynomial
open scoped BigOperators

/-- Each distinct monic integral seed appears once in the support. -/
noncomputable def integralSeedSupport {I : Type*} [Fintype I]
    (g : I → ℤ[X]) : ℤ[X] := by
  classical
  exact ∏ f ∈ Finset.univ.image g, f

theorem integralSeedSupport_monic {I : Type*} [Fintype I] (g : I → ℤ[X])
    (hm : ∀ i, (g i).Monic) : (integralSeedSupport g).Monic := by
  classical
  unfold integralSeedSupport
  apply monic_prod_of_monic
  intro f hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
  exact hm i

theorem integralSeedSupport_separable {I : Type*} [Fintype I] (g : I → ℤ[X])
    (hm : ∀ i, (g i).Monic) (hi : ∀ i, Irreducible ((g i).map (Int.castRingHom ℚ))) :
    ((integralSeedSupport g).map (Int.castRingHom ℚ)).Separable := by
  classical
  let η := Int.castRingHom ℚ
  have hinj : Function.Injective (mapRingHom η) := map_injective η Int.cast_injective
  unfold integralSeedSupport
  rw [Polynomial.map_prod]
  have step (T : Finset ℤ[X]) (hT : ∀ f ∈ T, (f.map η).Monic ∧ Irreducible (f.map η)) :
      (∏ f ∈ T, f.map η).Separable := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      have ha' := hT a (Finset.mem_insert_self _ _)
      have hTc (f : ℤ[X]) (hf : f ∈ T) := hT f (Finset.mem_insert_of_mem hf)
      apply ha'.2.separable.mul (ih hTc)
      apply IsCoprime.prod_right
      intro b hb
      rcases ha'.2.isCoprime_or_dvd (b.map η) with h | h
      · exact h
      · have he : a.map η = b.map η := eq_of_monic_of_associated ha'.1 (hTc b hb).1
          (ha'.2.associated_of_dvd (hTc b hb).2 h)
        apply False.elim (ha _)
        have he' : a = b := hinj he
        simpa [he'] using hb
  apply step
  intro f hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
  exact ⟨(hm i).map η, hi i⟩

theorem integralSeedSupport_eval_zero {I K : Type*} [Fintype I] [Field K]
    (g : I → ℤ[X]) (f : ℤ →+* K) (x : K) :
    ((integralSeedSupport g).map f).eval x = 0 ↔ ∃ i, ((g i).map f).eval x = 0 := by
  classical
  rw [integralSeedSupport, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨i, he⟩
  · rintro ⟨i, hi⟩
    exact ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩

theorem integralSeedSupport_dvd {I : Type*} [Fintype I] (g : I → ℤ[X]) (i : I) :
    g i ∣ integralSeedSupport g := by
  classical
  unfold integralSeedSupport
  exact Finset.dvd_prod_of_mem _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

theorem integralSeedSupport_rootSet {I K : Type*} [Fintype I] [Field K] [Algebra ℚ K]
    (g : I → ℤ[X]) (hm : ∀ i, (g i).Monic) (x : K) :
    x ∈ ((integralSeedSupport g).map (Int.castRingHom ℚ)).rootSet K ↔
      ∃ i, x ∈ ((g i).map (Int.castRingHom ℚ)).rootSet K := by
  let η := Int.castRingHom ℚ
  let μ := algebraMap ℚ K
  have hF : ((integralSeedSupport g).map η) ≠ 0 :=
    (((integralSeedSupport_monic g hm).map η).ne_zero)
  have hg (i : I) : ((g i).map η) ≠ 0 := ((hm i).map η).ne_zero
  have he (f : ℤ[X]) (hf : f.map η ≠ 0) : x ∈ (f.map η).rootSet K ↔
      (f.map (μ.comp η)).eval x = 0 := by
    rw [mem_rootSet_of_ne hf, ← eval_map_algebraMap, map_map]
  change x ∈ ((integralSeedSupport g).map η).rootSet K ↔ ∃ i, x ∈ ((g i).map η).rootSet K
  simp_rw [he (integralSeedSupport g) hF, he (g _) (hg _)]
  exact integralSeedSupport_eval_zero g (μ.comp η) x

#print axioms integralSeedSupport_separable
#print axioms integralSeedSupport_eval_zero

end CatalanCore.Uniform
