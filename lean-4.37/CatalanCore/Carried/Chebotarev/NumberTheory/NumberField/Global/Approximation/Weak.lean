/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.Units.Signature.Integer
public import CatalanCore.Carried.Chebotarev.RingTheory.Valuation.Approximation

set_option autoImplicit true

public section

open Filter IsDedekindDomain NumberField NumberField.InfinitePlace Set Topology
open scoped NNReal Topology WithZero

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

private abbrev FinitePlace (K : Type*) [Field K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K))) :=
  {v : HeightOneSpectrum (RingOfIntegers K) // v ∈ S}

private noncomputable def mixedAbsoluteValue
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)} :
    FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} → AbsoluteValue K ℝ
  | .inl v => (v.val.valuation K).toRealAbsoluteValue
  | .inr w => w.val.val

private theorem mixedAbsoluteValue_isNontrivial
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)}
    (v : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf}) :
    (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) v).IsNontrivial := by
  cases v with
  | inl v =>
      exact (Valuation.toRealAbsoluteValue_isNontrivial_iff (v.val.valuation K)).mpr inferInstance
  | inr w =>
      exact w.val.isNontrivial

private theorem finite_mixedAbsoluteValue_not_isEquiv_infinite
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)}
    (v : FinitePlace K Sₑ) (w : {w : InfinitePlace K // w ∈ Sinf}) :
    ¬(mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v)).IsEquiv
      (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inr w)) := by
  intro h
  have hfinite : mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v) (2 : K) ≤
      mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v) 1 := by
    rw [mixedAbsoluteValue, Valuation.toRealAbsoluteValue_le_iff, map_one,
      ← map_ofNat (algebraMap (RingOfIntegers K) K) 2]
    exact v.val.valuation_le_one (K := K) 2
  have hinfinite : ¬mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inr w) (2 : K) ≤
      mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inr w) 1 := by
    have hw : (1 : ℝ) < w.val.val (2 : K) := by
      rw [← InfinitePlace.coe_apply, ← Nat.cast_ofNat (R := K) (n := 2),
        InfinitePlace.map_natCast]
      norm_num
    simpa only [mixedAbsoluteValue, map_one, not_le] using hw
  exact hinfinite ((h (2 : K) 1).mp hfinite)

private theorem mixedAbsoluteValue_pairwise_not_isEquiv
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)} :
    Pairwise fun v w : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} =>
      ¬(mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) v).IsEquiv
        (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) w) := by
  intro v w hvw
  cases v with
  | inl v =>
      cases w with
      | inl w =>
          intro h
          apply hvw
          apply congrArg Sum.inl
          apply Subtype.ext
          exact HeightOneSpectrum.eq_of_valuation_isEquiv_valuation (K := K)
            ((Valuation.toRealAbsoluteValue_isEquiv_iff _ _).mp h)
      | inr w =>
          exact finite_mixedAbsoluteValue_not_isEquiv_infinite v w
  | inr v =>
      cases w with
      | inl w =>
          exact fun h => finite_mixedAbsoluteValue_not_isEquiv_infinite w v h.symm
      | inr w =>
          intro h
          apply hvw
          apply congrArg Sum.inr
          apply Subtype.ext
          exact (InfinitePlace.eq_iff_isEquiv (K := K)).mpr h

private theorem exists_mixed_approximation
    {Sₑ : Finset (HeightOneSpectrum (RingOfIntegers K))} {Sinf : Finset (InfinitePlace K)}
    (aₑ : FinitePlace K Sₑ → K) (ainf : {w : InfinitePlace K // w ∈ Sinf} → K)
    (εₑ : FinitePlace K Sₑ → ℤᵐ⁰) (hεₑ : ∀ v, εₑ v ≠ 0)
    (einf : {w : InfinitePlace K // w ∈ Sinf} → ℝ) (heinf : ∀ w, 0 < einf w) :
    ∃ x : K, (∀ v, v.val.valuation K (x - aₑ v) < εₑ v) ∧
      ∀ w, w.val (x - ainf w) < einf w := by
  classical
  choose p hp using fun (v : FinitePlace K Sₑ) => v.val.valuation_surjective K (εₑ v)
  let a : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} → K
    | .inl v => aₑ v
    | .inr w => ainf w
  let ρ : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} → ℝ
    | .inl v => mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v) (p v)
    | .inr w => einf w
  have hρ : ∀ i, 0 < ρ i := by
    rintro (v | w)
    · exact (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v)).pos_iff.mpr
        ((v.val.valuation K).ne_zero_iff.mp (hp v ▸ hεₑ v))
    · exact heinf w
  cases @isEmpty_or_nonempty (FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf}) with
  | inl h =>
      refine ⟨0,
        fun v => (h.false (Sum.inl (β := {w : InfinitePlace K // w ∈ Sinf}) v)).elim,
        fun w => (h.false (Sum.inr (α := FinitePlace K Sₑ) w)).elim⟩
  | inr h =>
      let _ := Fintype.ofFinite (FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf})
      let r := Finset.univ.inf' Finset.univ_nonempty ρ
      have hr : 0 < r := (Finset.lt_inf'_iff _).mpr fun i _ => hρ i
      obtain ⟨x, hx⟩ := (AbsoluteValue.denseRange_algebraMap_pi
          (v := fun i : FinitePlace K Sₑ ⊕ {w : InfinitePlace K // w ∈ Sinf} =>
            mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) i)
          (fun i => mixedAbsoluteValue_isNontrivial i)
          mixedAbsoluteValue_pairwise_not_isEquiv).exists_dist_lt
        (fun i => WithAbs.toAbs
          (mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) i) (a i)) (ε := r) hr
      refine ⟨x, fun v => ?_, fun w => ?_⟩
      · have hv := (dist_pi_lt_iff hr).mp hx (Sum.inl v)
        rw [dist_comm, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub] at hv
        simp only [a] at hv
        have hvρ : mixedAbsoluteValue (Sₑ := Sₑ) (Sinf := Sinf) (Sum.inl v)
            (x - aₑ v) < ρ (Sum.inl v) :=
          hv.trans_le (Finset.inf'_le ρ (Finset.mem_univ (Sum.inl v)))
        simp only [ρ] at hvρ
        rw [← hp v]
        exact lt_of_not_ge fun h => not_le.mpr hvρ
          ((Valuation.toRealAbsoluteValue_le_iff _).mpr h)
      · have hw := (dist_pi_lt_iff hr).mp hx (Sum.inr w)
        rw [dist_comm, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub] at hw
        simp only [a, mixedAbsoluteValue] at hw
        exact hw.trans_le (Finset.inf'_le ρ (Finset.mem_univ (Sum.inr w)))





/-- **Simultaneous approximation with prescribed signs.**  Given a finite set `S` of finite
places, a target `a v` and a nonzero radius `γ v` at each place of `S`, and a prescribed sign at
*every* real place, one and the same field unit of `K` approximates each finite target to within
its own radius and has each prescribed sign.

The finite conditions are independent of one another and of the archimedean ones; this is the
`Kˣ`-valued form of `weakApproximation_denseRange`, and it is what a congruence-and-positivity
statement for a modulus is built from. -/
theorem exists_fieldUnit_valuation_sub_lt_and_signHom_eq
    {S : Finset (HeightOneSpectrum (RingOfIntegers K))}
    (a : HeightOneSpectrum (RingOfIntegers K) → K)
    (γ : HeightOneSpectrum (RingOfIntegers K) → ℤᵐ⁰) (hγ : ∀ v ∈ S, γ v ≠ 0)
    (s : {w : InfinitePlace K // w.IsReal} → ℤˣ) :
    ∃ x : Kˣ, (∀ v ∈ S, v.valuation K ((x : K) - a v) < γ v) ∧ signHom x = s := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  -- The archimedean targets: absolute value one everywhere, with the prescribed signs.
  obtain ⟨b, hbabs, hbsign⟩ :=
    NumberField.exists_forall_apply_eq_one_and_embedding_of_isReal_eq (K := K) s
  obtain ⟨x, hxf, hxi⟩ := exists_mixed_approximation (Sₑ := S) (Sinf := Finset.univ)
    (fun v => a v.val) (fun w => b w.val) (fun v => γ v.val) (fun v => hγ v.val v.property)
    (fun _ => 1) (fun _ => one_pos)
  have hxi' : ∀ w : InfinitePlace K, w (x - b w) < w (b w) := fun w =>
    (hxi ⟨w, Finset.mem_univ w⟩).trans_eq (hbabs w).symm
  have hx0 := NumberField.InfinitePlace.ne_zero_of_apply_sub_lt (hxi' w₀)
  refine ⟨Units.mk0 x hx0, fun v hv => by simpa using hxf ⟨v, hv⟩, ?_⟩
  funext w
  have h := w.property.mul_pos_of_apply_sub_lt (hxi' w.val)
  rw [hbsign w] at h
  rcases Int.units_eq_one_or (s w) with hs | hs <;> rw [hs] at h ⊢
  · rw [signHom_apply_eq_one_iff, Units.val_mk0]
    simpa using h
  · rw [signHom_apply_eq_neg_one_iff, Units.val_mk0]
    simpa using h



end TauCeti.GlobalNumberFields
