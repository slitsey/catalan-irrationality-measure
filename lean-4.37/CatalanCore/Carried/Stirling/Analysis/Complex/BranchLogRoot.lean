/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import CatalanCore.Carried.Chebotarev.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

public section

namespace TauCeti

open Complex Set

/-- The branch of the logarithm **based at `a`**: the translate of Mathlib's principal branch that
takes the value `a` at the point `Complex.exp a`, its branch cut rotated away from there. -/
private noncomputable def logBranch (a v : ℂ) : ℂ := a + Complex.log (v / Complex.exp a)

/-- The branch based at `a` is complex differentiable wherever the translated point misses the
branch cut. -/
private theorem differentiableAt_logBranch {a v : ℂ} (h : v / Complex.exp a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (logBranch a) v :=
  ((differentiableAt_id.div_const _).clog h).const_add _

/-- **The branch based at `a` inverts `Complex.exp`** on the strip of height `2 π` centred at `a`,
because `Complex.log_exp` inverts it on `-π < im ≤ π`. -/
private theorem logBranch_exp {a w : ℂ} (h₁ : -Real.pi < (w - a).im) (h₂ : (w - a).im ≤ Real.pi) :
    logBranch a (Complex.exp w) = w := by
  rw [logBranch, ← Complex.exp_sub, Complex.log_exp h₁ h₂]
  ring

/-- Near any point of an open set, a continuous branch `L` of `log ∘ g` coincides with the
branch of the logarithm based at `L z₀`, composed with `g`: continuity confines `L z - L z₀` to
the strip on which that branch inverts `Complex.exp`. -/
private theorem eventuallyEq_logBranch_comp {U : Set ℂ} (hU : IsOpen U) {L g : ℂ → ℂ}
    (hL : ContinuousOn L U) (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    L =ᶠ[nhds z₀] logBranch (L z₀) ∘ g := by
  set w₀ : ℂ := L z₀ with hw₀
  -- `L` is continuous at `z₀` in the ambient sense, `U` being open.
  have hLat : ContinuousAt L z₀ := (hL.continuousAt (hU.mem_nhds hz₀))
  -- Continuity confines `L z - w₀` to the strip where the branch based at `w₀` inverts `exp`.
  have hstrip : ∀ᶠ z in nhds z₀, |(L z - w₀).im| < Real.pi := by
    have hcont : ContinuousAt (fun z => |(L z - w₀).im|) z₀ := by
      exact (continuous_abs.comp Complex.continuous_im).continuousAt.comp
        (hLat.sub continuousAt_const)
    have hz : |(L z₀ - w₀).im| < Real.pi := by
      simp [hw₀, Real.pi_pos]
    exact hcont (Iio_mem_nhds hz)
  filter_upwards [hstrip, hU.mem_nhds hz₀] with z hz hzU
  have hgz : g z = Complex.exp (L z) := (hEq hzU).symm
  simp only [Function.comp_apply, hgz]
  exact (logBranch_exp (by linarith [abs_lt.mp hz |>.1]) (le_of_lt (abs_lt.mp hz).2)).symm

/-- The value of `g` at `z₀`, translated by the branch based at `L z₀`, is `1`, which lies in the
slit plane. -/
private theorem div_exp_mem_slitPlane {U : Set ℂ} {L g : ℂ → ℂ}
    (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    g z₀ / Complex.exp (L z₀) ∈ Complex.slitPlane := by
  rw [← hEq hz₀, Function.comp_apply, div_self (Complex.exp_ne_zero _)]
  exact Complex.one_mem_slitPlane

/-- **The local upgrade.** A continuous branch `L` of `log ∘ g` on an open set is complex
differentiable wherever `g` is, because near any point it coincides with an honest local branch of
`log` composed with `g`. -/
private theorem differentiableAt_of_continuousOn_exp_comp {U : Set ℂ} (hU : IsOpen U)
    {L g : ℂ → ℂ} (hL : ContinuousOn L U) (hEq : EqOn (Complex.exp ∘ L) g U)
    (hg : DifferentiableOn ℂ g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    DifferentiableAt ℂ L z₀ :=
  ((differentiableAt_logBranch (div_exp_mem_slitPlane hEq hz₀)).comp z₀
    ((hg z₀ hz₀).differentiableAt (hU.mem_nhds hz₀))).congr_of_eventuallyEq
    (eventuallyEq_logBranch_comp hU hL hEq hz₀)

/-- **A holomorphic branch of `log ∘ g` on a simply connected domain.** If `g` is holomorphic and
nowhere zero on a simply connected open `U ⊆ ℂ`, there is a holomorphic `f` on `U` with
`exp ∘ f = g`. Mathlib's `Complex.exists_continuousOn_eqOn_exp_comp` supplies the branch; only its
holomorphy is added here. -/
theorem exists_differentiableOn_eqOn_exp_comp {U : Set ℂ} (hUc : IsSimplyConnected U)
    (hUo : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hU₀ : 0 ∉ g '' U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ EqOn (Complex.exp ∘ f) g U := by
  obtain ⟨L, hLc, hLeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hU₀
  refine ⟨L, fun z hz => ?_, hLeq⟩
  exact ((differentiableAt_of_continuousOn_exp_comp hUo hLc hLeq hg hz).differentiableWithinAt)













end TauCeti

open Complex Metric Set

