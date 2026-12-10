/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import CatalanCore.Carried.Chebotarev.Analysis.Asymptotics.Lemmas
import CatalanCore.Carried.Chebotarev.Analysis.MellinTransform.UpperTail
import CatalanCore.Carried.Chebotarev.NumberTheory.AbelSummation

set_option autoImplicit true

public section

open Finset Filter MeasureTheory Complex Asymptotics

open scoped Topology

namespace TauCeti.LSeries

/-! ### The partial-summation integral -/

/-- **Holomorphy of the partial-summation integral.** If the partial sums
`∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`, then
`s ↦ s * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1))` is complex-differentiable
on the half-plane `r < Re s`.

By Mathlib's `LSeries_eq_mul_integral` this function agrees with `LSeries f` wherever the series
converges in that half-plane, so it is an analytic continuation of `LSeries f` to `Re s > r`. -/
theorem differentiableOn_mul_integral_of_isBigO (f : ℕ → ℂ) {r : ℝ}
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)))
      {s | r < s.re} :=
  differentiableOn_id.mul <|
    differentiableOn_integral_mul_cpow_of_isBigO one_pos hO.comp_natFloor_rpow






/-- **Continuation of an L-series with its pole at `s = 1` removed.** If the partial sums
`∑ k ∈ Icc 1 n, f k` are `κ n + O(n ^ r)` and `LSeries f` converges absolutely on
`Re s > 1`, then there is a function holomorphic on the half-plane `Re s > r` that agrees with
`LSeries f s - κ / (s - 1)` on `Re s > 1`. When `r < 1`, so that the half-plane contains `s = 1`,
`LSeries f` therefore continues meromorphically to `Re s > r` with at most a simple pole, at
`s = 1`, of residue `κ`.

`TauCeti.exists_differentiableOn_eq_dedekindZeta_sub` is the Dedekind-zeta instance. -/
theorem exists_differentiableOn_eq_LSeries_sub_div_of_isBigO (f : ℕ → ℂ) (κ : ℂ) {r : ℝ}
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k - κ * n) =O[atTop] fun n ↦ (n : ℝ) ^ r)
    (hf : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | r < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = LSeries f s - κ / (s - 1) := by
  have hsum (n : ℕ) : ∑ k ∈ Icc 1 n, (f - κ • (1 : ℕ → ℂ)) k = ∑ k ∈ Icc 1 n, f k - κ * n := by
    simp [sum_sub_distrib, mul_comm]
  have hO' : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (f - κ • (1 : ℕ → ℂ)) k) =O[atTop]
      fun n ↦ (n : ℝ) ^ r := by
    simpa only [hsum] using hO
  -- Mathlib's integral representation needs a nonnegative exponent, so weaken `r` to `max r 0`.
  have hO₀ : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (f - κ • (1 : ℕ → ℂ)) k) =O[atTop]
      fun n ↦ (n : ℝ) ^ max r 0 := by
    refine hO'.trans <| .of_bound' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (mod_cast hn) (le_max_left r 0)
  -- Subtracting `κ` times the coefficients of the Riemann zeta function leaves partial sums
  -- `O(n ^ r)`, so the partial-summation integral of `f - κ` continues its `L`-series; add
  -- `κ (ζ(s) - 1/(s-1))`, which is entire (Mathlib's `riemannZeta₀`).
  -- The formula below is only used on `Re s > r`; elsewhere `G` is the required value itself.
  set F : ℂ → ℂ := fun s ↦ s * (∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, (f - κ • (1 : ℕ → ℂ)) k) * (t : ℂ) ^ (-(s + 1))) + κ * riemannZeta₀ s
    with hF
  have hdiff : DifferentiableOn ℂ F {s | r < s.re} :=
    (differentiableOn_mul_integral_of_isBigO _ hO').fun_add
      (differentiable_riemannZeta₀.const_mul _).differentiableOn
  refine ⟨fun s ↦ if r < s.re then F s else LSeries f s - κ / (s - 1),
    hdiff.congr fun s (hs : r < s.re) ↦ by simp only [hs, ↓reduceIte], fun s hs ↦ ?_⟩
  by_cases hrs : r < s.re
  swap
  · simp [hrs]
  have hs1 : LSeriesSummable (κ • (1 : ℕ → ℂ)) s :=
    LSeriesSummable.smul _ (LSeriesSummable_one_iff.mpr hs)
  have hs0 : s ≠ 1 := fun h ↦ by simp [h] at hs
  simp only [hrs, ↓reduceIte, hF]
  rw [← LSeries_eq_mul_integral _ (le_max_right r 0) (max_lt hrs (by linarith))
      ((hf s hs).sub hs1) hO₀,
    LSeries_sub (hf s hs) hs1, LSeries_smul, LSeries_one_eq_riemannZeta hs,
    riemannZeta_eq_inv_sub_add hs0]
  ring

end TauCeti.LSeries
