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
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Bornology.BoundedOperation

set_option autoImplicit true

public section

open Filter Topology

namespace Asymptotics

/-- **A linear asymptotic is a limit of ratios.** For an eventually nonzero `g`, `f = a g + o(g)`
if and only if `f / g` tends to `a`. -/
theorem isLittleO_sub_mul_iff_tendsto_div {α 𝕜 : Type*} [NormedDivisionRing 𝕜]
    {l : Filter α} {f g : α → 𝕜} {a : 𝕜} (hg : ∀ᶠ x in l, g x ≠ 0) :
    (fun x ↦ f x - a * g x) =o[l] g ↔ Tendsto (fun x ↦ f x / g x) l (𝓝 a) := by
  rw [isLittleO_iff_tendsto' (hg.mono fun x hx ↦ by simp [hx])]
  refine (tendsto_congr' (hg.mono fun x hx ↦ ?_)).trans tendsto_sub_nhds_zero_iff
  rw [sub_div, mul_div_cancel_right₀ _ hx]

/-- **A bounded `(σ - a) • f(σ)` bounds `f` by `(σ - a)⁻¹`.** If `(σ - a) • f(σ) = O(1)` along a
filter `l` on a normed division ring `𝕜` on which eventually `σ ≠ a`, then `f(σ) = O((σ - a)⁻¹)`
along `l`. The boundedness holds in particular when the values of `f` lie in a seminormed group,
whose norm is continuous, and `(σ - a) • f(σ)` has a limit along `l` (`Filter.Tendsto.isBigO_one`).
The action of `𝕜` need only be a multiplicative action with `‖c • x‖ ≤ ‖c‖ * ‖x‖`, as
`norm_smul_le` gives for any bounded scalar action preserving zero (`SMulZeroClass`) on a
seminormed additive group. Typical choices of `l` are the one-sided and punctured
neighbourhoods of `a`. For `𝕜 = ℝ`, `a = 1` and `l = 𝓝[>] 1` this is how such a bound is
usually obtained for a Dedekind zeta function or an `L`-series near `s = 1`, from the limit of
`(s - 1) L(s)` along the real axis. -/
theorem isBigO_inv_sub_of_sub_smul_isBigO_one {𝕜 E : Type*} [NormedDivisionRing 𝕜] [Norm E]
    [MulAction 𝕜 E] (hb : ∀ (c : 𝕜) (x : E), ‖c • x‖ ≤ ‖c‖ * ‖x‖)
    {l : Filter 𝕜} {f : 𝕜 → E} {a : 𝕜} (hne : ∀ᶠ σ in l, σ ≠ a)
    (h : (fun σ ↦ (σ - a) • f σ) =O[l] fun _ ↦ (1 : ℝ)) :
    f =O[l] fun σ ↦ (σ - a)⁻¹ := by
  obtain ⟨C, hC⟩ := h.bound
  refine .of_bound C ?_
  filter_upwards [hne, hC] with σ hσ hCσ
  rw [norm_one, mul_one] at hCσ
  rw [← inv_smul_smul₀ (sub_ne_zero.2 hσ) (f σ), mul_comm]
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left hCσ (norm_nonneg _))




/-- **A power bound on a sequence passes to its step function.** If `u n = O(n ^ r)` as
`n → ∞`, then `u ⌊t⌋₊ = O(t ^ r)` as `t → ∞`, for every real exponent `r`. -/
theorem IsBigO.comp_natFloor_rpow {E : Type*} [Norm E] {u : ℕ → E} {r : ℝ}
    (hu : u =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    (fun t : ℝ ↦ u ⌊t⌋₊) =O[atTop] (· ^ r) := by
  have hmax : (fun t : ℝ ↦ max t 0) =ᶠ[atTop] fun t ↦ t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact max_eq_left ht
  have hequiv : (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) ~[atTop] fun t ↦ max t 0 :=
    isEquivalent_nat_floor.congr_right hmax.symm
  exact (hu.comp_tendsto tendsto_nat_floor_atTop).trans <|
    (hequiv.rpow fun _ ↦ le_max_right _ _).isBigO.congr' EventuallyEq.rfl
      (hmax.fun_comp fun t ↦ t ^ r)








end Asymptotics

namespace TauCeti






end TauCeti
