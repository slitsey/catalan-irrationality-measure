/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.Ideal.Congruence
public import CatalanCore.Carried.Chebotarev.RingTheory.DedekindDomain.SInteger.Quotient

set_option autoImplicit true

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Reduction to one is equivalent to the local valuation bounds for multiplicative
congruence, even for elements not assumed to be units. -/
theorem sIntegerToQuotient_eq_one_iff (m : Ideal R) (hm : m ≠ ⊥)
    (x : ({v : HeightOneSpectrum R | v.asIdeal ∣ m}ᶜ).integer K) :
    m.sIntegerToQuotient x = 1 ↔ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ m →
      v.valuation K ((x : K) - 1) ≤
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk m).factors : ℤ)) := by
  obtain ⟨a, b, hb, hab⟩ :=
    m.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one
      (fun v hv ↦ x.property v (by simpa using hv))
  have hnum : m.sIntegerToQuotient x = 1 ↔ a - 1 ∈ m := by
    rw [m.sIntegerToQuotient_eq x hb hab]
    exact Ideal.Quotient.mk_eq_one_iff_sub_mem a
  -- A denominator congruent to one is a local unit at each prime divisor of m.
  have hval (v : HeightOneSpectrum R) (hv : v.asIdeal ∣ m) :
      v.valuation K ((x : K) - 1) = v.intValuation (a - b) := by
    have hbv : b ∉ v.asIdeal := by
      intro hbv
      apply v.isPrime.ne_top
      apply (Ideal.eq_top_iff_one _).mpr
      simpa using v.asIdeal.sub_mem hbv (Ideal.le_of_dvd hv hb)
    have hbval : v.valuation K (algebraMap R K b) = 1 :=
      v.valuation_eq_one_iff_notMem.mpr hbv
    have hb0 : algebraMap R K b ≠ 0 := by
      intro h
      simp [h] at hbval
    have hxsub : (x : K) - 1 = algebraMap R K (a - b) / algebraMap R K b := by
      rw [map_sub, hab]
      field_simp
    rw [hxsub, map_div₀, valuation_of_algebraMap, hbval, div_one]
  -- Assemble the prime-power conditions back into membership in the finite ideal.
  have hlocal : a - b ∈ m ↔ ∀ v : HeightOneSpectrum R, v.asIdeal ∣ m →
      v.intValuation (a - b) ≤
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk m).factors : ℤ)) := by
    conv_lhs => rw [← Ideal.iInf_maxPowDividing_eq hm, Submodule.mem_iInf]
    constructor
    · intro h v _
      exact (v.intValuation_le_pow_iff_mem _ _).mpr (h v)
    · intro h v
      by_cases hv : v.asIdeal ∣ m
      · exact (v.intValuation_le_pow_iff_mem _ _).mp (h v hv)
      · have hz : (Associates.mk v.asIdeal).count (Associates.mk m).factors = 0 := by
          by_contra hne
          exact hv ((Associates.count_ne_zero_iff_dvd hm v.irreducible).mp hne)
        rw [maxPowDividing, hz, pow_zero, Ideal.one_eq_top]
        exact Submodule.mem_top
  rw [hnum, ← m.sub_mem_iff_left hb, sub_sub_sub_cancel_right]
  refine hlocal.trans (forall_congr' fun v ↦ forall_congr' fun hv ↦ ?_)
  rw [hval v hv]




end Ideal
