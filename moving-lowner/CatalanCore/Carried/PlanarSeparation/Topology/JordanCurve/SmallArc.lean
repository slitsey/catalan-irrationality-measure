/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import CatalanCore.Carried.PlanarSeparation.Topology.Circle.Arc
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import CatalanCore.Carried.PlanarSeparation.Topology.JordanCurve.Separation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Two nearby points cut a small arc off a Jordan curve

`TauCeti/Topology/JordanCurve/Separation.lean` cuts a Jordan curve at two of its points into two
arcs. That cutting is purely qualitative: it says nothing about the *size* of the two pieces. This
file adds the quantitative statement, for a Jordan curve in a metric space: **as the two cut points
approach each other, one of the two arcs shrinks**. Given `ε > 0` there is a `δ > 0` such that any
two points of the curve at distance less than `δ` cut off an arc of diameter at most `ε`.

The statement is not a formality — it is exactly where compactness of the curve enters. Two points
of a Jordan curve that are close in the ambient space need not be close *along* the curve for any
individual pair; what makes them close along the curve is that the parametrization by the circle is
a homeomorphism of a compact space, hence uniformly continuous in both directions.

## Use in the Carathéodory boundary correspondence

Carathéodory's boundary correspondence for a Jordan domain runs, in its analytic half, the
length–area method on circular crosscuts (`TauCeti/Analysis/Complex/Conformal/Crosscut/Basic.lean`):
a crosscut of the disc at a boundary point is mapped by the Riemann map to a crosscut of `Ω` whose
*endpoints* on `∂Ω` are close, by the length–area estimate
`TauCeti.exists_diam_image_ball_inter_sphere_le`. To convert that into the collar bound
`TauCeti.exists_continuousOn_closedBall_eqOn` asks for, one needs the *region* the image crosscut
cuts off to be small, and that region is bounded by the crosscut together with one of the two arcs
into which its endpoints cut `∂Ω`. So the geometric input needed is precisely that two nearby
points of the Jordan curve `∂Ω` cut off an arc of small diameter — which is what this file
supplies, at the generality of an arbitrary Jordan curve in a metric space.

## The argument

Everything is transported from the model curve, and the transport is quantitative, so the comparison
of the chord with the arc on the circle comes first. It is not specific to Jordan curves and lives
in `TauCeti/Topology/Circle/Metric.lean`: the chord is at most the arc
(`TauCeti.diam_circleExp_image_Icc_le`), and conversely the *shorter* of the two arc lengths
`Circle.angleDiff` separating two points is at most `π / 2` times their chord
(`TauCeti.min_angleDiff_le_pi_div_two_mul_dist`). The converse bound is the one that matters here:
it is what turns a hypothesis about the ambient distance into a bound on an arc.

Together these give `TauCeti.exists_isPreconnected_union_eq_compl_pair_circle_diam_le`: two points
of the circle (when they coincide the short piece is empty) cut it into two preconnected pieces, the
first of which stays of diameter at most `π / 2` times their distance after the cut points are put
back. The two pieces are Mathlib's open arcs `Circle.path z w '' Set.Ioo 0 1` and
`Circle.path w z '' Set.Ioo 0 1`, whose covering of the cut circle is
`Circle.compl_range_path` together with `Circle.range_path_inter_range_path`, and each of them with
its two endpoints lies in the closed arc `Circle.range_path`, a `Circle.exp` image of an interval of
angles, on which the diameter bound is immediate. Only preconnectedness of the pieces is recorded,
not the openness and path-connectedness of
`TauCeti.exists_isOpen_isPathConnected_union_eq_compl_pair_circle`; that is all the transport below
consumes.

The transport then runs both uniform continuities of the parametrization `TauCeti.jordanParam` of
`TauCeti/Topology/JordanCurve/Basic.lean` at once: one converts "the two points are close in
`X`" into "their parameters are close on the circle", the other converts "the parameter arc is
short" into "its image has small diameter". That transport is carried out in one step, which
*builds* a small arc. The main statement below then only has to *locate* that arc inside an
arbitrary separating decomposition; that part is set-theoretic except for its closing step, which
compares diameters and so still needs the curve to be bounded.

## Identifying the arcs

The conclusion is stated so that it constrains *any* decomposition of `C \ {p, q}` into two arcs,
rather than only the one this file happens to build:
`TauCeti.IsJordanCurve.exists_pos_forall_diam_le`
says that for `A` and `B` disjoint with union `C \ {p, q}` and separating preconnected sets — the
exact conclusion of `TauCeti.IsJordanCurve.exists_isPathConnected_union_eq_sdiff_pair` — one of
`A ∪ {p, q}`, `B ∪ {p, q}` has diameter at most `ε`. That works because the separating property
applied to the two transported pieces pins each of them inside `A` or inside `B`, and a piece that
swallows both makes the other one empty. Feeding it the arcs of that theorem gives the packaged form
`TauCeti.IsJordanCurve.exists_pos_forall_exists_diam_le`, in which the *first* arc is the small one.

The two cut points are kept in the set whose diameter is bounded because that is the set a consumer
needs: the small arc is used as a boundary curve, joined to a crosscut ending at `p` and `q`, so the
endpoints must lie in the small set. It is also the stronger statement, `Metric.diam A ≤ ε`
following by `Metric.diam_mono`. No incidence statement such as `p ∈ closure A` can be added at this
generality, since `A = ∅` and `B = C \ {p, q}` satisfy every hypothesis.

## Generality

Unlike `TauCeti/Topology/JordanCurve/Separation.lean`, whose statements are for an arbitrary
topological space, the results here need a metric on the ambient space to speak of `Metric.diam` and
of two points being close, so `X` carries a `PseudoMetricSpace` instance. Nothing else is assumed:
in particular the curve is not required to lie in `ℂ`, so `∂Ω` may be met at whatever generality a
consumer has it.

## Joining the two points by an injective path

A consumer that *joins* the small arc to another one — gluing two arcs along their two common
endpoints into a closed curve — needs it as a path rather than as a set, and needs that path
injective, since a path-connected set carries paths with arbitrary repetitions. The last two
statements below supply exactly that, and nothing more: an injective path with the two prescribed
endpoints, running inside the curve, whose range is of small diameter. They relate its range to
neither of the two arcs of the cut above.

Their witness on the circle is Mathlib's arc `Circle.path`, injective by
`Circle.path_injective_of_ne` and reversed by `Path.symm` when the counterclockwise direction is the
long way round; transporting it along the parametrization, which is injective and continuous, gives
an injective path along the curve. Its diameter is bounded by the same two uniform continuities,
which are recorded here once and spent by both transports.

## Main results

* `TauCeti.exists_isPreconnected_union_eq_compl_pair_circle_diam_le` — two points cut the
  circle into two preconnected arcs, the first of which is of diameter at most `π / 2` times their
  distance even after the two points are put back, and
  `TauCeti.exists_path_injective_diam_range_le_circle` — two distinct points of the circle are the
  endpoints of an injective path whose range has diameter at most `π / 2` times their distance.
* `TauCeti.IsJordanCurve.exists_pos_forall_diam_le` — **the main statement**: for every `ε > 0`
  there is a `δ > 0` such that two points `p`, `q` of a Jordan curve at distance less than
  `δ` cut it into two arcs one of which has diameter at most `ε` together with `p` and `q`.
* `TauCeti.IsJordanCurve.exists_pos_forall_exists_diam_le` — the same packaged with the cutting
  itself, producing the two arcs with the small one named first.
* `TauCeti.IsJordanCurve.exists_pos_forall_exists_path_injective_diam_le` — two nearby points of a
  Jordan curve are the endpoints of an injective path along it whose range is of diameter at
  most `ε`.

## References

* Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Ch. 2.
* C. Carathéodory, *Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung*,
  Math. Ann. **73** (1913).
-/

public section

namespace TauCeti

open Metric Set Topology

open scoped Real

/-! ## Cutting the circle into a short arc and a long one -/

variable {X : Type*} [PseudoMetricSpace X] {C : Set X} {ε : ℝ}

/-- **A Jordan curve has, near any of its points, a compact preconnected arc
missing that point whose complement lies in a given ball around it.**  The
compact arc `S` is the image of a closed circle arc under the Jordan
parametrization, chosen small enough that its complement `C \ S` — the open
window through `a` — stays inside `ball a r`. For a point `a` off the curve, `S = C` works. -/
theorem IsJordanCurve.exists_isCompact_isPreconnected_notMem_sdiff_subset_ball
    (hJ : IsJordanCurve C) {a : X} {r : ℝ} (hr : 0 < r) :
    ∃ S ⊆ C, IsCompact S ∧ IsPreconnected S ∧ a ∉ S ∧ C \ S ⊆ ball a r := by
  by_cases ha : a ∈ C
  swap
  · exact ⟨C, subset_rfl, hJ.isCompact, hJ.isConnected.isPreconnected, ha, by simp⟩
  obtain ⟨e⟩ := isJordanCurve_iff.mp hJ
  set g : Circle → X := jordanParam e
  have hginj : Function.Injective g := jordanParam_injective e
  have hgrange : range g = C := range_jordanParam e
  have hgc : Continuous g := continuous_jordanParam e
  obtain ⟨u₀, hu₀⟩ : a ∈ range g := by rw [hgrange]; exact ha
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective u₀
  have hga : g (Circle.exp θ₀) = a := by rw [hθ₀, hu₀]
  have hcont : ContinuousAt (fun θ : ℝ => g (Circle.exp θ)) θ₀ :=
    (hgc.comp Circle.exp.continuous).continuousAt
  obtain ⟨η₀, hη₀, hη⟩ := Metric.continuousAt_iff.mp hcont r hr
  set η : ℝ := min η₀ (π / 2)
  have hηpos : 0 < η := lt_min hη₀ (by positivity)
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  set K : Set Circle := Circle.exp '' Icc (θ₀ + η) (θ₀ - η + 2 * π)
  set S : Set X := g '' K
  have hSC : S ⊆ C := by rw [← hgrange]; exact image_subset_range _ _
  have hScompact : IsCompact S :=
    (isCompact_Icc.image Circle.exp.continuous).image hgc
  have hSpre : IsPreconnected S :=
    (isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn).image _ hgc.continuousOn
  refine ⟨S, hSC, hScompact, hSpre, ?_, ?_⟩
  · rintro ⟨u, huK, hu⟩
    have : u = Circle.exp θ₀ := hginj (hu.trans hga.symm)
    subst this
    obtain ⟨θ, hθ, hθeq⟩ := huK
    have hnot : Circle.exp θ₀ ∈ (Circle.exp '' Icc (θ₀ + η) (θ₀ - η + 2 * π))ᶜ := by
      rw [compl_circleExp_image_Icc]
      refine ⟨θ₀ + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hnot ⟨θ, hθ, hθeq⟩
  · rintro z ⟨hzC, hzS⟩
    rw [← hgrange] at hzC
    obtain ⟨u, rfl⟩ := hzC
    have huK : u ∉ K := fun h => hzS ⟨u, h, rfl⟩
    have hu : u ∈ Circle.exp '' Ioo (θ₀ - η + 2 * π) (θ₀ + η + 2 * π) := by
      have huK' : u ∈ (Circle.exp '' Icc (θ₀ + η) (θ₀ - η + 2 * π))ᶜ := huK
      rwa [compl_circleExp_image_Icc] at huK'
    obtain ⟨θ, hθ, rfl⟩ := hu
    have hshift : Circle.exp θ = Circle.exp (θ - 2 * π) := by
      have hθ2 : θ = (θ - 2 * π) + 2 * π := by ring
      conv_lhs => rw [hθ2]
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [hshift, mem_ball, ← hga]
    apply hη
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]

end TauCeti
