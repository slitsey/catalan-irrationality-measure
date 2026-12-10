/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

set_option autoImplicit true

public section

namespace TauCeti.LSeries

open Asymptotics Complex Filter
open scoped Topology

/-- **The `3-4-1` nonvanishing criterion.** Let `f₀`, `f₁`, `f₂` be complex functions and `t` real.
Suppose that, as `σ → 1⁺` through real values,

* `1 ≤ ‖f₀(σ) ^ 3 * f₁(σ + it) ^ 4 * f₂(σ + 2it)‖` eventually;
* `f₀(σ) = O((σ - 1)⁻¹)`;

and that `f₁` is differentiable over `ℝ` at `1 + it` (as any complex differentiable function is)
and `f₂` is continuous at `1 + 2it`. Then `f₁ (1 + it) ≠ 0`.

The bound is the one an Euler product and `3 + 4 cos θ + cos 2θ ≥ 0` give when `f₀`, `f₁`, `f₂` are
the series of the trivial character, of a character `χ`, and of `χ²`; the analytic hypotheses are
where a continuation of these series across `Re s = 1` is used. -/
theorem ne_zero_of_threeFourOne {f₀ f₁ f₂ : ℂ → ℂ} {t : ℝ}
    (hbound : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      1 ≤ ‖f₀ σ ^ 3 * f₁ (σ + I * t) ^ 4 * f₂ (σ + 2 * I * t)‖)
    (h₀ : (fun σ : ℝ ↦ f₀ σ) =O[𝓝[>] 1] fun σ : ℝ ↦ (σ - 1)⁻¹)
    (h₁ : DifferentiableAt ℝ f₁ (1 + I * t)) (h₂ : ContinuousAt f₂ (1 + 2 * I * t)) :
    f₁ (1 + I * t) ≠ 0 := by
  intro hz
  -- The horizontal line `σ ↦ σ + c` through `c + 1` tends to `c + 1` as `σ → 1⁺`.
  have hline (c : ℂ) : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + c) (𝓝[>] 1) (𝓝 (1 + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by simpa using (continuous_ofReal.add_const c).tendsto 1
  -- Since `f₁` vanishes at `1 + it`, it is `O(σ - 1)` along the horizontal line.
  have H₁ : (fun σ : ℝ ↦ f₁ (σ + I * t)) =O[𝓝[>] 1] fun σ : ℝ ↦ σ - 1 := by
    have := h₁.isBigO_sub.comp_tendsto (hline (I * t))
    simp only [Function.comp_def, hz, sub_zero, add_sub_add_right_eq_sub] at this
    exact this.trans (isBigO_of_le _ fun σ ↦ by simp [← ofReal_one, ← ofReal_sub])
  have H₂ : (fun σ : ℝ ↦ f₂ (σ + 2 * I * t)) =O[𝓝[>] 1] fun _ : ℝ ↦ (1 : ℝ) :=
    (h₂.tendsto.comp (hline (2 * I * t))).isBigO_one ℝ
  -- Hence the product is `O((σ - 1)⁻³ (σ - 1)⁴) = O(σ - 1)`, which tends to `0`.
  have H : (fun σ : ℝ ↦ f₀ σ ^ 3 * f₁ (σ + I * t) ^ 4 * f₂ (σ + 2 * I * t)) =o[𝓝[>] 1]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hlin : (fun σ : ℝ ↦ σ - 1) =o[𝓝[>] 1] fun _ : ℝ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).mpr <| tendsto_sub_nhds_zero_iff.mpr nhdsWithin_le_nhds
    refine (((h₀.pow 3).mul (H₁.pow 4)).mul H₂).trans_isLittleO (hlin.congr' ?_ .rfl)
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ.ne'
    field_simp
  -- But the product is bounded below by `1`, so `1 = o(1)`, which is absurd.
  exact isLittleO_irrefl (.of_forall fun _ ↦ one_ne_zero) <|
    (IsBigO.of_bound' (by simpa using hbound)).trans_isLittleO H

end TauCeti.LSeries
