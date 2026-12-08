/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Instances.Nat

/-!
# Metric balls and spheres in normed spaces

This file records how the affine map `y ↦ c • y +ᵥ x` pulls metric balls, closed balls, and
spheres back to their corresponding sets centered at zero.

The preimage formulas need only `[Norm 𝕜] [SMul 𝕜 E] [NormSMulClass 𝕜 E]` on the
scalars and their action. Balls and closed balls require `0 < ‖c‖`; spheres only require
`‖c‖ ≠ 0`. Over a normed division ring these conditions are equivalent to `c ≠ 0`, via
`norm_pos_iff` and `norm_ne_zero_iff` respectively. For a distributive action, scaling by `c`
pulls `Metric.ball (c • x) (‖c‖ * r)` back to `Metric.ball x r`
(`TauCeti.preimage_smul_ball_smul_norm`).

Sets that agree on `ball x (r * R)` have preimages under the blow-up map `y ↦ x + r • y`,
`r > 0`, that agree on `ball 0 R` (`TauCeti.preimage_add_smul_inter_ball_eq`), and hence the same
symmetric difference with any set inside it (`TauCeti.preimage_add_smul_symmDiff_inter_eq`).

The range formulas identify a positive real scaling of the unit sphere, and its translate by `a`,
with the sphere of that radius about zero, respectively about `a`, in a seminormed real vector
space. Two points on a sphere of nonzero radius
centered at zero lie on the same line exactly when they are equal or antipodal.

The normalization lemmas compute the norm of `R⁻¹ • z` when `R ≥ 0` and characterize the unit
norm conditions for `R⁻¹ • z` when `R > 0`.
They need only a norm homogeneous under real scalar multiplication; no additive structure
or metric on the vector type is required.

For `0 < ε`, the rescaling `z ↦ ε⁻¹ • (z - y)` pulls `closedBall 0 R` back to
`closedBall y (ε * R)` (`TauCeti.inv_smul_sub_mem_closedBall_zero_iff`), so composing it with a
function supported in the closed unit ball gives a function supported in `closedBall y ε`
(`TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall`). It likewise pulls `ball 0 R` back to
`ball y (ε * R)` (`TauCeti.preimage_inv_smul_sub_ball_zero`).

In a nontrivial real normed space, one ball lies in another exactly when its radius plus the
distance between the centres is at most the radius of the other. The sufficiency holds in every
pseudometric space (`Metric.closedBall_subset_closedBall'`, `Metric.ball_subset_ball'`); the
necessity uses a point of the smaller ball on the far side of its centre. A concentric annulus
`ball x R \ closedBall x r` in a seminormed real space with nontrivial topology is nonempty
exactly when `r < R` and `0 < R` (`TauCeti.ball_sdiff_closedBall_nonempty_iff`).

In a seminormed real space, no point of an open ball disjoint from `ball c r`, `r ≠ 0`, lies on
the sphere of radius `r` about `c` (`TauCeti.norm_sub_ne_of_disjoint_ball`).

A set on which `1 + ‖ξ‖ ^ 2 ≤ b R ^ 2`, `R ≥ 0`, lies in the closed ball of radius `√b R` about
zero (`TauCeti.subset_closedBall_of_one_add_norm_sq_le`).

For `t ≥ 0`, the outer parallel set `K + t • closedBall 0 1` of a compact set `K` is its closed
`t`-thickening (`IsCompact.add_smul_closedBall_eq_cthickening`). If `x ∈ S` and
`2 ‖x - y‖ ≤ δ`, the ball of radius `‖x - y‖` about the midpoint of `x` and `y` lies in the closed
`δ`-thickening of `S` (`TauCeti.ball_midpoint_subset_cthickening`).

A scalar of norm one maps the product of a set with a ball about zero to itself when it acts on the
ball factor (`TauCeti.mapsTo_prodMk_smul_ball`). A scalar `c` maps the ball of radius `R` about
zero into the ball of radius `ρ` once `‖c‖ * R < ρ` (`TauCeti.smul_mem_ball_zero_of_norm_mul_lt`).

A closed ball of positive radius is homeomorphic to the closed unit ball by a rescaling that
matches the boundary spheres (`TauCeti.exists_homeomorph_closedBall_one_norm_eq`).

Half the difference body of a bounded set lies in a ball of half its diameter. A bounded set
centrally symmetric up to translation lies in a ball of half its diameter about its center.

The balls of radius `‖v‖ / 2` about the points `x + j • v`, `j : ℕ`, are pairwise disjoint
(`TauCeti.pairwise_disjoint_ball_add_natCast_smul`).

For `ρ ≤ ‖ξ‖ / 2`, the points of the dilate `t • ball ξ ρ` with `t > 0` have norms strictly between
`t ‖ξ‖ / 2` and `3 t ‖ξ‖ / 2` (`TauCeti.norm_bounds_of_mem_smul_ball`), so the dilates
`c ^ k • ball ξ ρ` with `c ≥ 3` are pairwise disjoint (`TauCeti.pairwise_disjoint_pow_smul_ball`).

Along any nonzero-norm direction, a sufficiently large positive ray parameter pushes any base point
outside any closed ball (`TauCeti.exists_pos_add_smul_notMem_closedBall`).
-/

public section

namespace TauCeti

section Preimage

variable {𝕜 E P : Type*} [Norm 𝕜] [SeminormedAddCommGroup E]
  [SMul 𝕜 E] [NormSMulClass 𝕜 E] [PseudoMetricSpace P] [NormedAddTorsor E P]

end Preimage

section PreimageSMul

variable {𝕜 E : Type*} [Norm 𝕜] [SeminormedAddCommGroup E] [DistribSMul 𝕜 E]
  [NormSMulClass 𝕜 E]

end PreimageSMul

section Locality

open scoped symmDiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r R : ℝ}

end Locality

section ProdBall

open Metric Set

variable {α 𝕜 E : Type*} [Norm 𝕜] [SeminormedAddCommGroup E] [SMul 𝕜 E] [NormSMulClass 𝕜 E]

end ProdBall

section SMulBall

open Metric

variable {𝕜 E : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E] [SMul 𝕜 E]
  [NormSMulClass 𝕜 E]

end SMulBall

section Sphere

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two points of a sphere of nonzero radius centered at zero in a real seminormed space
lie on the same line exactly when they are equal or antipodal. -/
@[simp]
theorem coe_mem_span_singleton_iff {r : ℝ} (hr : r ≠ 0) {x p : Metric.sphere (0 : E) r} :
    (x : E) ∈ ℝ ∙ (p : E) ↔ x = p ∨ x = -p := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have habs : |a| = 1 := by
      apply (mul_eq_right₀ hr).1
      simpa [← ha, norm_smul] using norm_eq_of_mem_sphere x
    rcases (abs_eq zero_le_one).1 habs with rfl | rfl
    · exact Or.inl (Subtype.ext (by rw [← ha, one_smul]))
    · exact Or.inr (Subtype.ext (by rw [← ha, coe_neg_sphere, neg_one_smul]))
  · rintro (rfl | rfl)
    · exact Submodule.mem_span_singleton_self _
    · rw [coe_neg_sphere]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

/-- The unit sphere minus `p` and `-p` is the set of its points off the line through `p`. -/
theorem compl_singleton_inter_compl_singleton_neg_eq (p : Metric.sphere (0 : E) 1) :
    ({p}ᶜ ∩ {-p}ᶜ : Set (Metric.sphere (0 : E) 1)) =
      ({x | (x : E) ∉ ℝ ∙ (p : E)} : Set (Metric.sphere (0 : E) 1)) := by
  ext x
  simp [not_or]

end Sphere

section Normalization

variable {E : Type*} [Norm E] [SMul ℝ E] [NormSMulClass ℝ E]

end Normalization

section Rescaling

open Metric

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end Rescaling

section Subset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {x y : E} {r s : ℝ}

end Subset

section Annulus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NontrivialTopology E]
  {x : E} {r R : ℝ}

end Annulus

section DisjointBall

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end DisjointBall

section JapaneseBracket

variable {E : Type*} [SeminormedAddCommGroup E]

end JapaneseBracket

end TauCeti

section Parallel

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end Parallel

namespace TauCeti

open Metric Set
open scoped Pointwise

section Diameter

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end Diameter

section Dilate

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end Dilate

section Rescaling

end Rescaling

section Disjoint

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end Disjoint

section Escape

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end Escape

section Midpoint

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end Midpoint

end TauCeti
