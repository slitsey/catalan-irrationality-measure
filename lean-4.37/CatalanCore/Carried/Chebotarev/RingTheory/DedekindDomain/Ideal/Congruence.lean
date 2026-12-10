/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Factorization

set_option autoImplicit true

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem valuation_eq_one_of_congruence_bound {m : Ideal R} (hm : m ≠ ⊥)
    {x : Kˣ} (hx : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ m →
      v.valuation K ((x : K) - 1) ≤
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk m).factors : ℤ)))
    {v : HeightOneSpectrum R} (hv : v.asIdeal ∣ m) : v.valuation K (x : K) = 1 := by
  have hpos : 0 < (Associates.mk v.asIdeal).count (Associates.mk m).factors :=
    Nat.pos_of_ne_zero ((Associates.count_ne_zero_iff_dvd hm v.irreducible).mpr hv)
  have hlt := (hx v hv).trans_lt
    (WithZero.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr (Int.natCast_pos.mpr hpos)))
  simpa only [add_sub_cancel] using Valuation.map_one_add_of_lt (v.valuation K) hlt

/-- The subgroup of fraction-field units congruent to one locally modulo a nonzero
ideal. Only primes dividing the ideal impose a condition. -/
def congruenceSubgroup (m : Ideal R) (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (hm : m ≠ ⊥) : Subgroup Kˣ := by
  let P (x : Kˣ) := ∀ v : HeightOneSpectrum R, v.asIdeal ∣ m →
    v.valuation K ((x : K) - 1) ≤
      WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk m).factors : ℤ))
  exact {
    carrier := {x | P x}
    one_mem' := by intro v _; simp
    mul_mem' := by
      intro x y hx hy v hv
      have hxy : ((x * y : Kˣ) : K) - 1 = (x : K) * ((y : K) - 1) + ((x : K) - 1) := by
        push_cast
        ring
      refine (hxy ▸ Valuation.map_add (v.valuation K) _ _).trans (max_le ?_ (hx v hv))
      rw [map_mul, valuation_eq_one_of_congruence_bound hm hx hv, one_mul]
      exact hy v hv
    inv_mem' := by
      intro x hx v hv
      have hxy : ((x⁻¹ : Kˣ) : K) - 1 = -(((x : K) - 1) * (x : K)⁻¹) := by
        rw [Units.val_inv_eq_inv_val]
        field_simp
        ring
      rw [hxy, Valuation.map_neg, map_mul, map_inv₀,
        valuation_eq_one_of_congruence_bound hm hx hv, inv_one, mul_one]
      exact hx v hv }

/-- Membership is the valuation bound at every prime divisor of the ideal. -/
@[simp]
theorem mem_congruenceSubgroup_iff {m : Ideal R} {hm : m ≠ ⊥} {x : Kˣ} :
    x ∈ congruenceSubgroup m K hm ↔
      ∀ v : HeightOneSpectrum R, v.asIdeal ∣ m →
        v.valuation K ((x : K) - 1) ≤
          WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk m).factors : ℤ)) :=
  Iff.rfl

/-- A fraction-field unit congruent to one is a local unit at every prime dividing the ideal. -/
theorem valuation_eq_one_of_mem_congruenceSubgroup {m : Ideal R} {hm : m ≠ ⊥}
    {x : Kˣ} (hx : x ∈ congruenceSubgroup m K hm) {v : HeightOneSpectrum R}
    (hv : v.asIdeal ∣ m) : v.valuation K (x : K) = 1 :=
  valuation_eq_one_of_congruence_bound hm (mem_congruenceSubgroup_iff.mp hx) hv

/-- Congruence modulo a multiple implies congruence modulo a divisor. -/
theorem congruenceSubgroup_antitone {m n : Ideal R} {hm : m ≠ ⊥} {hn : n ≠ ⊥}
    (h : m ∣ n) : congruenceSubgroup n K hn ≤ congruenceSubgroup m K hm := by
  intro x hx
  refine mem_congruenceSubgroup_iff.mpr fun v hv ↦ ?_
  refine (mem_congruenceSubgroup_iff.mp hx v (hv.trans h)).trans
    (WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr ?_)))
  exact Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr hn)
    (Associates.irreducible_mk.mpr v.irreducible) (Associates.mk_le_mk_of_dvd h)


/-- For a fraction-field unit represented by a base-ring element, local congruence is ordinary
congruence: its representative minus one belongs to the ideal. -/
theorem mem_congruenceSubgroup_iff_sub_one_mem {m : Ideal R} {hm : m ≠ ⊥}
    {x : Kˣ} {a : R} (hxa : (x : K) = algebraMap R K a) :
    x ∈ congruenceSubgroup m K hm ↔ a - 1 ∈ m := by
  have hsub : (x : K) - 1 = algebraMap R K (a - 1) := by
    rw [map_sub, map_one, hxa]
  rw [mem_congruenceSubgroup_iff]
  simp only [hsub, valuation_of_algebraMap, intValuation_le_pow_iff_mem]
  constructor
  · intro h
    rw [← Ideal.iInf_maxPowDividing_eq hm, Submodule.mem_iInf]
    intro v
    by_cases hv : v.asIdeal ∣ m
    · exact h v hv
    · have hzero : (Associates.mk v.asIdeal).count (Associates.mk m).factors = 0 := by
        by_contra hne
        exact hv ((Associates.count_ne_zero_iff_dvd hm v.irreducible).mp hne)
      -- Mathlib defines maxPowDividing by this prime power.
      rw [maxPowDividing, hzero, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  · intro h v _
    exact ((le_count_associates_iff_le_pow v hm _).mp le_rfl) h


end Ideal
