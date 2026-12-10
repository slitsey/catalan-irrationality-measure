/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
import CatalanCore.Carried.Chebotarev.Analysis.SpecialFunctions.Log.NegLogOneSub
import CatalanCore.Carried.Chebotarev.Analysis.SpecialFunctions.Pow.Bounds
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Convergence
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Counting
import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic

set_option autoImplicit true

public section

open IsDedekindDomain NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- For `1 ≤ s`, the local ratio `N(𝔭) ^ (-s)` of a height-one prime is at most `1/2`, because
`N(𝔭) ≥ 2`. -/
theorem absNorm_rpow_neg_le_half (P : HeightOneSpectrum (𝓞 K)) {s : ℝ} (hs : 1 ≤ s) :
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 :=
  Real.rpow_neg_le_half (TauCeti.two_le_absNorm_asIdeal_real P) hs

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- For `1 < s`, the real logarithms `-log (1 - N(𝔭) ^ (-s))` of the Euler factors of the Dedekind
zeta function are summable over the height-one primes. -/
theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) := by
  refine ((summable_absNorm_rpow_primes_of_one_lt hs).mul_left 2).of_nonneg_of_le
    (fun P ↦ (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (by
      have hpos : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
        linarith [P.absNorm_rpow_neg_le_half hs.le]
      linarith [Real.log_le_sub_one_of_pos hpos])) (fun P ↦ ?_)
  -- On `[0, 1/2]`, `x + 2 x ^ 2 ≤ 2 x`.
  have hx0 : 0 ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by positivity
  have hx := P.absNorm_rpow_neg_le_half hs.le
  nlinarith [Real.neg_log_one_sub_le_add_two_mul_sq hx]

/-- **The real Euler product of the Dedekind zeta function in exponential form.** For real
`s > 1`, `ζ_K(s)` is the exponential of the convergent real sum
`∑_𝔭 -log (1 - N(𝔭) ^ (-s))` over the height-one primes of `𝓞 K`. In particular `ζ_K(s)` is a
positive real number, and that sum is its real logarithm.

This is `TauCeti.MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries` for the trivial
weight, with each principal logarithm identified with a real one. -/
theorem dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    dedekindZeta K s = (Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))) : ℂ) := by
  have hsum : Summable
      (idealTerm K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction (s : ℂ)) := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
    exact summable_idealTerm_one_iff.mpr (by simpa using hs)
  rw [dedekindZeta_eq_LSeries_normCoeff_one,
    ← MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    ← MultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries _ hsum, Complex.ofReal_exp,
    Complex.ofReal_tsum]
  congr 1
  refine tsum_congr fun P ↦ ?_
  have hpos : 0 ≤ 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s) := by
    linarith [P.absNorm_rpow_neg_le_half hs.le]
  rw [Complex.ofReal_neg, Complex.ofReal_log hpos, MultiplicativeIdealWeight.one_apply,
    ite_eq_right P.ne_bot]
  push_cast [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [Complex.cpow_neg, one_div]

/-- For real `s > 1`, the real part of `ζ_K(s)` is the exponential of `∑_𝔭 -log (1 - N(𝔭) ^ (-s))`.
-/
theorem dedekindZeta_re_eq_exp {s : ℝ} (hs : 1 < s) :
    (dedekindZeta K s).re = Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))) := by
  rw [dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub hs, Complex.ofReal_re]

/-- **The real logarithm of the Dedekind zeta function.** For real `s > 1`, the real logarithm of
`ζ_K(s)` is the convergent sum `∑_𝔭 -log (1 - N(𝔭) ^ (-s))` over the height-one primes of `𝓞 K`.
-/
theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K s).re = ∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) := by
  rw [dedekindZeta_re_eq_exp hs, Real.log_exp]

/-- For real `s > 1`, the real part of `ζ_K(s)` is positive. -/
theorem dedekindZeta_re_pos {s : ℝ} (hs : 1 < s) : 0 < (dedekindZeta K s).re := by
  rw [dedekindZeta_re_eq_exp hs]
  exact Real.exp_pos _

end TauCeti
