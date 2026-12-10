module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Replicate
public import Mathlib

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial

theorem roots_eq_multiset_of_degree {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K]
    (p : K[X]) (points : Multiset K)
    (hw : ∀ z, points.count z≤p.rootMultiplicity z) (hd : p.natDegree≤points.card) :
    p.roots=points := by
  classical
  have hh : points≤p.roots := Multiset.le_iff_count.mpr
    (fun z => by simpa only [Polynomial.count_roots] using hw z)
  exact (Multiset.eq_of_le_of_card_le hh ((Polynomial.card_roots' p).trans hd)).symm

noncomputable def weightedRoots {K ι : Type*} [Fintype ι] (r : ι → K) (m : ι → ℕ) : Multiset K :=
  (Finset.univ.val.map (fun i => Multiset.replicate (m i) (r i))).sum

theorem weightedRoots_card {K ι : Type*} [Fintype ι] (r : ι → K) (m : ι → ℕ) :
    (weightedRoots r m).card=∑ i, m i := by
  classical
  simp [weightedRoots,Multiset.card_sum,Multiset.map_map]

theorem weightedRoots_count_le {K ι : Type*} [CommRing K] [IsDomain K] [DecidableEq K] [Fintype ι]
    (p : K[X]) (r : ι → K) (m : ι → ℕ) (hr : Function.Injective r)
    (hm : ∀ i, m i≤p.rootMultiplicity (r i)) (z : K) :
    (weightedRoots r m).count z≤p.rootMultiplicity z := by
  classical
  rw [weightedRoots,Multiset.count_sum]
  change (∑ i, (Multiset.replicate (m i) (r i)).count z)≤p.rootMultiplicity z
  simp only [Multiset.count_replicate]
  by_cases hz : ∃ i, r i=z
  · obtain ⟨i,rfl⟩ := hz
    simpa [hr.eq_iff] using hm i
  · have hn : ∀ i, r i≠z := by simpa using hz
    simp [hn]

theorem roots_eq_weighted_of_degree {K ι : Type*} [CommRing K] [IsDomain K] [Fintype ι]
    (p : K[X]) (r : ι → K) (m : ι → ℕ) (hr : Function.Injective r)
    (hm : ∀ i, m i≤p.rootMultiplicity (r i)) (hd : p.natDegree≤∑ i, m i) :
    p.roots=weightedRoots r m := by
  classical
  apply roots_eq_multiset_of_degree p (weightedRoots r m)
  · exact weightedRoots_count_le p r m hr hm
  · simpa only [weightedRoots_card] using hd

theorem weightedRoots_count {K ι : Type*} [DecidableEq K] [Fintype ι]
    (r : ι → K) (m : ι → ℕ) (hr : Function.Injective r) (i : ι) :
    (weightedRoots r m).count (r i) = m i := by
  classical
  rw [weightedRoots,Multiset.count_sum]
  change (∑ j, (Multiset.replicate (m j) (r j)).count (r i)) = m i
  simp [Multiset.count_replicate,hr.eq_iff]

theorem mem_weightedRoots {K ι : Type*} [Fintype ι] (r : ι → K) (m : ι → ℕ) (z : K) :
    z ∈ weightedRoots r m ↔ ∃ i, 0 < m i ∧ r i = z := by
  classical
  simp [weightedRoots,Multiset.mem_sum,Multiset.mem_map,Multiset.mem_replicate,
    and_assoc,eq_comm,Nat.pos_iff_ne_zero]

#print axioms roots_eq_weighted_of_degree

end CatalanCore.Uniform.Root.G239.Curve
