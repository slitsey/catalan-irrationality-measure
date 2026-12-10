/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import CatalanCore.Carried.WeakLaplacian.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import CatalanCore.Carried.WeakLaplacian.Analysis.Calculus.ContDiff.IsOpen

/-!
# Extending finite-dimensional smooth germs

A function smooth on an open set has a globally smooth, compactly supported representative
which agrees with it near a prescribed compact subset, has topological support in that open set,
and vanishes wherever the original function does. This allows local smooth fields to be used in
global integral identities, and lets cut-off vector fields keep the rest points of the original.

A function which is smooth, of finite or infinite order, on a neighbourhood of a point of a
finite-dimensional real normed space agrees near that point with a globally smooth function of
the same order, and a function of finite order `n` which is `C^n` at every point of a compact set
agrees near that set with a globally `C^n` function (`IsCompact.exists_contDiff_eventuallyEq`).
A smooth bump function performs the extension while preserving the original
function near the base point. Since the bump is compactly supported, so is the representative,
and a representative of order at least one is moreover globally Lipschitz.

Dually, a function smooth outside a compact set agrees near every point outside a larger compact
set with a globally smooth function, obtained by cutting it off near the origin
(`TauCeti.exists_contDiff_eventually_eventuallyEq`). This lets estimates at infinity be proved for
globally smooth functions only.

A function which is `C^n` at every point of a sphere can be filled in across the open ball it
bounds: it agrees near every point outside the ball with a function which is `C^n` at every point
of the closed ball (`TauCeti.exists_contDiffAt_closedBall_eventuallyEq`).

These general calculus lemmas are used by the parameter-dependent ODE construction for the
Lie-group exponential, and by the construction of a local flow out of the global solution of a
globally Lipschitz field. Filling in a hole reduces Stokes' formula on a disc with
holes to Stokes' formula on a closed disc.
-/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function smooth on an open set has a globally smooth, compactly supported representative
agreeing with it near every point of any prescribed compact subset of that set. The representative
vanishes wherever the function does. -/
theorem ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact [FiniteDimensional ℝ E]
    {n : ℕ∞} {f : E → F} {K U : Set E} (hf : ContDiffOn ℝ n f U)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      Function.support g ⊆ Function.support f ∧ ∀ x ∈ K, g =ᶠ[nhds x] f := by
  obtain ⟨ψ, hψ, -, hψone, hψcpt, hψsupp⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  have hg : ContDiff ℝ n (fun x ↦ ψ x • f x) := by
    apply ContMDiff.contDiff
    refine contMDiff_of_tsupport fun x hx ↦ ?_
    have hxU : x ∈ U := hψsupp (tsupport_smul_subset_left ψ f hx)
    exact ((hψ.of_le (by simp)).contDiffAt.smul
      ((hf x hxU).contDiffAt (hU.mem_nhds hxU))).contMDiffAt
  refine ⟨fun x ↦ ψ x • f x, hg, hψcpt.smul_right,
    (tsupport_smul_subset_left ψ f).trans hψsupp, Function.support_smul_subset_right ψ f, ?_⟩
  intro x hx
  filter_upwards [hψone x hx] with y hy
  simp only [hy, one_smul]

/-- A function which is `C^n`, for a finite order `n`, at every point of a compact subset of a
finite-dimensional real normed space agrees near that compact set with a compactly supported
globally `C^n` function. -/
theorem IsCompact.exists_contDiff_eventuallyEq [FiniteDimensional ℝ E] (n : ℕ) {f : E → F}
    {K : Set E} (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ HasCompactSupport g ∧ ∀ x ∈ K, g =ᶠ[nhds x] f := by
  obtain ⟨U, hU, hKU, hfU⟩ := TauCeti.exists_isOpen_superset_contDiffOn (by simp) hf
  obtain ⟨g, hg, hgc, -, -, hgf⟩ := hfU.exists_contDiff_eventuallyEq_on_isCompact hK hU hKU
  exact ⟨g, hg, hgc, hgf⟩

namespace TauCeti

open Filter Topology

open Metric

end TauCeti
