/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Counting
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Estimates
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Weight
public import CatalanCore.Carried.Chebotarev.NumberTheory.LSeries.SumCoeff

set_option autoImplicit true

public section

namespace TauCeti

open Filter Asymptotics IsDedekindDomain MeasureTheory
open scoped ComplexConjugate nonZeroDivisors NumberField Topology

variable {K : Type*} [Field K] [NumberField K]

/-- **Cancellation in the ideal partial sums of a unitary weight.** There is a constant `C` with
`‖∑_{N(I) ≤ x} χ(I)‖ ≤ C * x ^ (1 - 1 / [K : ℚ])` for every real cutoff `x ≥ 1`, the sum running
over the nonzero integral ideals of absolute norm at most `x`. -/
def HasCancellation (χ : UnitaryIdealWeight K) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    ‖idealSummatory K χ.toIdealArithmeticFunction x‖ ≤
      C * x ^ (1 - 1 / (Module.finrank ℚ K : ℝ))

/-- The cancellation exponent `1 - 1 / [K : ℚ]` is less than `1`. -/
theorem cancellationExponent_lt_one : 1 - 1 / (Module.finrank ℚ K : ℝ) < 1 := by
  have h : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  linarith [one_div_pos.mpr h]

/-- **Cancellation is an asymptotic bound.** A weight has cancellation exactly when its ideal
partial sums are `O(x ^ (1 - 1 / [K : ℚ]))` as `x → ∞`: on any bounded range of cutoffs `x ≥ 1`
the partial sums are bounded by an ideal count, so the eventual bound is uniform. -/
theorem hasCancellation_iff_isBigO {χ : UnitaryIdealWeight K} :
    HasCancellation χ ↔
      (fun x : ℝ ↦ idealSummatory K χ.toIdealArithmeticFunction x) =O[atTop]
        fun x : ℝ ↦ x ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  set θ : ℝ := 1 - 1 / (Module.finrank ℚ K : ℝ)
  constructor
  · rintro ⟨C, hC⟩
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hC x hx
  · intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hc
    have hθ : 0 ≤ θ := by
      have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hd)).mpr hd)
    set M : ℝ := ∑ k ∈ Finset.Icc 1 ⌊x₀⌋₊, ‖normCoeff K (1 : IdealArithmeticFunction K) k‖
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨max c M, fun x hx ↦ ?_⟩
    have hxθ : 1 ≤ x ^ θ := Real.one_le_rpow hx hθ
    rcases le_total x₀ x with hx₀x | hxx₀
    · have hbound := hx₀ x hx₀x
      rw [Real.norm_of_nonneg (by positivity)] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · calc ‖idealSummatory K χ.toIdealArithmeticFunction x‖
          ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ‖normCoeff K χ.toIdealArithmeticFunction k‖ := by
            rw [idealSummatory_eq_sum_Icc_normCoeff]
            exact norm_sum_le _ _
        _ ≤ M := (Finset.sum_le_sum fun k _ ↦
              UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K χ k).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.floor_mono hxx₀)) fun _ _ _ ↦ norm_nonneg _)
        _ ≤ max c M * x ^ θ :=
            (le_max_right c M).trans (le_mul_of_one_le_right (hM.trans (le_max_right c M)) hxθ)






/-- **Cancellation bounds the partial sums of the norm coefficients**, in the `O(n ^ r)` form of
Mathlib's `LSeries_eq_mul_integral`. -/
theorem HasCancellation.isBigO_sum_normCoeff {χ : UnitaryIdealWeight K} (hχ : HasCancellation χ) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, normCoeff K χ.toIdealArithmeticFunction k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨C, hC⟩ := hχ
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← Nat.floor_natCast (R := ℝ) n, ← idealSummatory_eq_sum_Icc_normCoeff, Nat.floor_natCast,
    Real.norm_of_nonneg (by positivity)]
  exact hC n (by exact_mod_cast hn)

/-- **The continued L-function of a unitary weight**, defined by partial summation:
`s * ∫_{1}^{∞} (∑_{N(I) ≤ t} χ(I)) t ^ (-(s + 1)) dt`.

On `Re s > 1` it is the norm-regrouped L-series of `χ`
(`TauCeti.continuedLFunctionOfWeight_eq_LSeries`); under `TauCeti.HasCancellation χ` it is
holomorphic on `Re s > 1 - 1 / [K : ℚ]` (`TauCeti.differentiableOn_continuedLFunctionOfWeight`).
Where the integral does not converge it takes the junk value of Mathlib's Bochner integral. -/
noncomputable def continuedLFunctionOfWeight (χ : UnitaryIdealWeight K) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ),
    idealSummatory K χ.toIdealArithmeticFunction t * (t : ℂ) ^ (-(s + 1))

/-- The continued L-function as the integral of Mathlib's `LSeries_eq_mul_integral`, over the
partial sums of the norm coefficients. -/
theorem continuedLFunctionOfWeight_eq_mul_integral (χ : UnitaryIdealWeight K) (s : ℂ) :
    continuedLFunctionOfWeight χ s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, normCoeff K χ.toIdealArithmeticFunction k) *
        (t : ℂ) ^ (-(s + 1)) := by
  simp only [continuedLFunctionOfWeight, idealSummatory_eq_sum_Icc_normCoeff]

/-- **The continued L-function is the L-series on `Re s > 1`.** For every unitary weight, with or
without cancellation, `continuedLFunctionOfWeight χ` agrees with the `LSeries` of the norm
coefficients of `χ` to the right of `1`, where that series converges absolutely. -/
theorem continuedLFunctionOfWeight_eq_LSeries (χ : UnitaryIdealWeight K) {s : ℂ}
    (hs : 1 < s.re) :
    continuedLFunctionOfWeight χ s = LSeries (normCoeff K χ.toIdealArithmeticFunction) s := by
  rw [continuedLFunctionOfWeight_eq_mul_integral]
  refine (LSeries_eq_mul_integral' _ zero_le_one (by simpa using hs) ?_).symm
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans
    (isBigO_sum_norm_normCoeff_one K)
  rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  exact Finset.sum_le_sum fun k _ ↦
    UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K χ k

/-- **Cancellation continues the L-series of a weight.** If `χ` has cancellation, its continued
L-function is holomorphic on the half-plane `Re s > 1 - 1 / [K : ℚ]`, which contains the line
`Re s = 1`. -/
theorem differentiableOn_continuedLFunctionOfWeight {χ : UnitaryIdealWeight K}
    (hχ : HasCancellation χ) :
    DifferentiableOn ℂ (continuedLFunctionOfWeight χ)
      {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} := by
  rw [funext (continuedLFunctionOfWeight_eq_mul_integral χ)]
  exact LSeries.differentiableOn_mul_integral_of_isBigO _ hχ.isBigO_sum_normCoeff


/-- **Deleting finitely many Euler factors, to the right of `1`.** Where the norm-regrouped series
converge absolutely, restricting a unitary weight away from a finite set `S` of primes multiplies
its continued `L`-function by the reciprocals `∏ 𝔭 ∈ S, (1 - χ(𝔭) N(𝔭) ^ (-s))` of the deleted
local factors. -/
theorem continuedLFunctionOfWeight_restrictAway_of_one_lt_re (χ : UnitaryIdealWeight K)
    (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ} (hs : 1 < s.re) :
    continuedLFunctionOfWeight
        (χ.restrictAway (S : Set (HeightOneSpectrum (𝓞 K))) S.finite_toSet) s =
      continuedLFunctionOfWeight χ s *
        ∏ 𝔭 ∈ S, (1 - χ.val 𝔭.asIdeal / (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ s) := by
  rw [continuedLFunctionOfWeight_eq_LSeries _ hs, continuedLFunctionOfWeight_eq_LSeries _ hs,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_restrictAway]
  exact χ.val.LSeries_restrictAway S (by
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
    exact summable_idealTerm_of_unitary_of_one_lt_re χ hs)









end TauCeti
