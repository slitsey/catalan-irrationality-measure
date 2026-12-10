/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

Adapted from TauCeti/Algebra/Polynomial/Sturm/Infinity.lean, using the
already carried finite-interval Sturm theorem. No TauCeti module is imported.
-/
module

public import CatalanCore.Uniform.Root.G239.Curve.InfinitySigns
public import CatalanCore.Carried.Sturm.Root

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.SturmInfinity

open Polynomial TauCeti.Sturm

noncomputable def variationsTop {R : Type*} [Semiring R] [LinearOrder R]
    (cs : List R[X]) : ℕ := List.signVariations (cs.map Polynomial.leadingCoeff)
noncomputable def variationsBot {R : Type*} [Ring R] [LinearOrder R]
    (cs : List R[X]) : ℕ :=
  List.signVariations (cs.map (fun p => p.leadingCoeff*(-1)^p.natDegree))

theorem variations_eq_top {R : Type*} [Semiring R] [LinearOrder R]
    {cs : List R[X]} {x : R}
    (h : ∀ p∈cs, SignType.sign (p.eval x)=SignType.sign p.leadingCoeff) :
    signVariationsAt cs x=variationsTop cs := by
  rw [signVariationsAt_def,variationsTop]
  apply List.signVariations_congr
  simp only [List.map_map]
  exact List.map_congr_left h

theorem variations_eq_bot {R : Type*} [Ring R] [LinearOrder R]
    {cs : List R[X]} {x : R}
    (h : ∀ p∈cs, SignType.sign (p.eval x)=SignType.sign (p.leadingCoeff*(-1)^p.natDegree)) :
    signVariationsAt cs x=variationsBot cs := by
  rw [signVariationsAt_def,variationsBot]
  apply List.signVariations_congr
  simp only [List.map_map]
  exact List.map_congr_left h

theorem exists_top {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (cs : List R[X]) (hne : ∀ p∈cs, p≠0) :
    ∃ B : R, (∀ x, B<x → signVariationsAt cs x=variationsTop cs) ∧
      ∀ p∈cs, ∀ r, p.eval r=0 → r≤B := by
  obtain ⟨B,hB⟩ := InfinitySigns.exists_signs_atTop cs
  refine ⟨B,?_,?_⟩
  · exact fun x hx => variations_eq_top (fun p hp => hB p hp x hx)
  · intro p hp r hr
    by_contra! hBr
    have hs := hB p hp r hBr
    rw [hr,sign_zero] at hs
    exact leadingCoeff_ne_zero.mpr (hne p hp) (sign_eq_zero_iff.mp hs.symm)

theorem exists_bot {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (cs : List R[X]) (hne : ∀ p∈cs, p≠0) :
    ∃ B : R, (∀ x, x<B → signVariationsAt cs x=variationsBot cs) ∧
      ∀ p∈cs, ∀ r, p.eval r=0 → B≤r := by
  obtain ⟨B,hB⟩ := InfinitySigns.exists_signs_atBot cs
  refine ⟨B,?_,?_⟩
  · exact fun x hx => variations_eq_bot (fun p hp => hB p hp x hx)
  · intro p hp r hr
    by_contra! hrB
    have hs := hB p hp r hrB
    rw [hr,sign_zero] at hs
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hne p hp))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (sign_eq_zero_iff.mp hs.symm)

theorem root_count {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {p : R[X]} {cs : List R[X]}
    (h : IsSignedRemainderSeq (p::cs)) (hseed : IsTarskiSeed p 1 (cs.head?.getD 0)) :
    (variationsBot (p::cs) : ℤ)-variationsTop (p::cs)=p.roots.toFinset.card := by
  classical
  obtain ⟨A,hA,hL⟩ := exists_bot (p::cs) h.nonzero
  obtain ⟨B,hB,hR⟩ := exists_top (p::cs) h.nonzero
  let a := A-1
  let b := max A B+1
  have haA : a<A := sub_one_lt _
  have hBb : B<b := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hab : a<b := haA.trans (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  have hf : p.roots.toFinset.filter (fun r => a<r ∧ r<b)=p.roots.toFinset := by
    apply Finset.filter_true_of_mem
    intro r hr
    have hz := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
    exact ⟨haA.trans_le (hL p (by simp) r hz),(hR p (by simp) r hz).trans_lt hBb⟩
  have hna : p.eval a≠0 := fun hz => (hL p (by simp) a hz).not_gt haA
  have hnb : p.eval b≠0 := fun hz => (hR p (by simp) b hz).not_gt hBb
  have hs := TauCeti.Sturm.sum_sign h hseed hab hna hnb
  rw [hA a haA,hB b hBb,hf] at hs
  simpa using hs

theorem root_count_below {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {p : R[X]} {cs : List R[X]} (c : R)
    (h : IsSignedRemainderSeq (p::cs)) (hseed : IsTarskiSeed p 1 (cs.head?.getD 0))
    (hc : p.eval c ≠ 0) :
    (variationsBot (p::cs) : ℤ)-signVariationsAt (p::cs) c =
      (p.roots.toFinset.filter (fun r => r < c)).card := by
  classical
  obtain ⟨A,hA,hL⟩ := exists_bot (p::cs) h.nonzero
  let a := min A c-1
  have haA : a < A := (sub_one_lt _).trans_le (min_le_left _ _)
  have hac : a < c := (sub_one_lt _).trans_le (min_le_right _ _)
  have hf : p.roots.toFinset.filter (fun r => a < r ∧ r < c) =
      p.roots.toFinset.filter (fun r => r < c) := by
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hr,_,hrc⟩; exact ⟨hr,hrc⟩
    · rintro ⟨hr,hrc⟩
      have hz := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
      exact ⟨hr,haA.trans_le (hL p (by simp) r hz),hrc⟩
  have hna : p.eval a ≠ 0 := fun hz => (hL p (by simp) a hz).not_gt haA
  have hs := TauCeti.Sturm.sum_sign h hseed hac hna hc
  rw [hA a haA,hf] at hs
  simpa using hs

#print axioms root_count_below
#print axioms root_count

end CatalanCore.Uniform.Root.G239.Curve.SturmInfinity
