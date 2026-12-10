/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hölder functions: a `dist` criterion, extension from a dense set, sums, and the seminorm

A Hölder bound stated with `dist` is equivalent to `HolderOnWith`, which Mathlib phrases with
`edist`. A function with bounded oscillation which satisfies a Hölder bound between nearby points
is Hölder, which turns Hölder bounds on the pieces of a cover into one on the whole set, and is
Hölder with every smaller exponent, with a constant depending on the scale; in particular, so is a
function which is Lipschitz between nearby points, and a locally Lipschitz function is Hölder of
every exponent at most one on each compact subset of its domain. Local Hölder bounds around the
points of a compact set are uniform on a thickening of the set.

A function which is Hölder continuous on a dense subset `s` of a pseudo-emetric space and takes
values in a complete emetric space extends to a function which is Hölder continuous on the whole
space, with the same constant and exponent.

For a positive exponent, the extension at a point of the closure of `s` is the limit of the
function along `s` (Mathlib's `extendFrom`), and the Hölder inequality passes from `s × s` to its
closure because both of its sides are continuous; the closure of a dense set is the whole space.
For exponent zero the Hölder condition only bounds the distances by the
constant, and the extension is the function itself on `s` and a constant off `s`, which need not
be continuous.

This is how an almost-everywhere Hölder estimate becomes a Hölder continuous representative: a set
of full measure for a measure that is positive on open sets is dense.

Sums, differences and finite sums of Hölder functions, also with natural multiplicities, are
Hölder, with the sum of the constants, so a sum over a finite type with a common constant `C` is
Hölder with constant `card ι * C`; a scalar multiple `a • f` is Hölder with the constant
multiplied by `‖a‖₊`; the reciprocal of a Hölder function bounded away from zero is Hölder; the
second differences `f (x + h) + f (x - h) - 2 f x` of a Hölder function on a normed group are
bounded by twice its constant times `‖h‖ ^ r`; and a pointwise limit of Hölder functions with a
common constant is Hölder with that constant.
For `0 < α < 1`, a series of pieces bounded by `a 2^{-jα}` and Lipschitz with constants
`b 2^{j(1-α)}` is `α`-Hölder; this is the dyadic summation behind the Hölder regularity of
Littlewood–Paley series.
Postcomposition with an isometry keeps the constant and the exponent, and postcomposition with a
`K`-Lipschitz map keeps the exponent and multiplies the constant by `K`. A function bounded by `M`
is Hölder of exponent zero with constant `2 M`.

Finally, on a metric space the infimum defining Mathlib's extended Hölder seminorm `eHolderNorm r f`
is attained, so the seminorm is the best constant in the Hölder inequality. Equivalently, it is the
supremum of the difference quotients `edist (f x) (f y) / edist x y ^ r` over pairs of distinct
points, the form in which Hölder seminorms are written in analysis texts.
Its truncation `nnHolderNorm r f` is homogeneous in scalar multiples of `f`, whether or not `f` is
Hölder. For `r = 1` it is the Lipschitz seminorm, the least Lipschitz constant. The seminorm is
lower semicontinuous for pointwise convergence, unchanged by postcomposition with an isometry (in
particular by an isometric star), and satisfies the Leibniz estimate
`[f g]_r ≤ ‖f‖_∞ [g]_r + ‖g‖_∞ [f]_r` for products of bounded maps into a seminormed ring.

By subadditivity of `t ↦ t ^ α`, the cusp `x ↦ ‖x‖ ^ α` is `α`-Hölder with constant `1` for
`α ≤ 1`.

For an `α`-Hölder `f` and a `β`-Hölder `g` between pseudo-extended metric spaces, the
`α β`-Hölder seminorm of `f ∘ g` is at most the seminorm of `f` times the `α`-th power of the
seminorm of `g`.

A family of maps that are Hölder near each point of a set, with a common constant and a common
positive exponent, is equicontinuous on that set
(`TauCeti.equicontinuousOn_of_forall_holderOnWith`).

## Main declarations

* `HolderOnWith.of_dist_le`: a Hölder bound stated with `dist` gives `HolderOnWith`; the converse
  is Mathlib's `HolderOnWith.dist_le`.
* `HolderOnWith.sub`: differences preserve the exponent and add the Hölder constants.
* `MemHolder.sub`: the difference of two `r`-Hölder functions is `r`-Hölder.
* `holderOnWith_iff_dist_le`: `HolderOnWith` is equivalent to the Hölder bound stated with `dist`.
* `HolderOnWith.isBounded_image`: a function Hölder on a bounded set has bounded image.
* `HolderOnWith.of_le_of_dist_le`: a function satisfying a `β`-Hölder bound between points at
  distance less than `δ > 0`, with values within distance `D` of each other, is `γ`-Hölder for
  `γ ≤ β`, with constant `K δ^(β - γ) + D δ^(-γ)`.
* `LipschitzOnWith.holderOnWith_of_norm_le`: a bounded `L`-Lipschitz function with norm bound
  `M` is Hölder of any exponent at most one with constant `L + 2 M`.
* `LocallyLipschitzOn.exists_holderOnWith_of_isCompact`: a function locally Lipschitz on `s` is
  Hölder of any exponent at most one on each compact subset of `s`.
* `HolderOnWith.of_dist_lt_of_dist_le`: a function satisfying a Hölder bound with constant `K`
  between points at distance less than `δ`, with values within distance `D` of each other, is
  Hölder with constant `K + D δ^(-r)`.
* `HolderOnWith.comp_const_smul`: precomposing with a rescaling `z ↦ a • z` multiplies the Hölder
  constant by `‖a‖ ^ r`.
* `HolderOnWith.dist_le_mul_rpow_of_mem_ball`: on a ball of radius `ρ`, a Hölder function with
  constant `C` and exponent `r` stays within `C ρ^r` of its value at the centre.
* `HolderOnWith.extend_of_dense`: a Hölder function on a dense set extends to a Hölder
  function on the whole space.
* `Isometry.comp_holderOnWith`, `Isometry.comp_holderWith`: postcomposition with an isometry
  preserves Hölder bounds.
* `Isometry.holderWith_comp_iff`: postcomposition with an isometry preserves global Hölder bounds
  in both directions.
* `LipschitzWith.comp_holderOnWith`, `LipschitzWith.comp_holderWith`: postcomposition with a
  `K`-Lipschitz map keeps the exponent and multiplies the Hölder constant by `K`.
* `HolderWith.comp_lipschitzWith_one`: precomposition with a `1`-Lipschitz map keeps the Hölder
  constant and exponent.
* `HolderWith.sum`: a finite sum of Hölder functions is Hölder.
* `HolderOnWith.congr`: Hölder continuity on a set transfers to a function agreeing there.
* `HolderOnWith.prodMk`: a pair of Hölder functions with a common exponent is Hölder.
* `HolderOnWith.add`: sums of Hölder functions on a set.
* `HolderOnWith.smul`: scalar multiples of Hölder functions on a set.
* `HolderWith.norm_add_add_sub_two_nsmul_le`: the second differences of an `r`-Hölder function
  with constant `C` are at most `2 C ‖h‖ ^ r`.
* `HolderOnWith.inv₀`: the reciprocal of a Hölder function bounded away from zero is Hölder.
* `HolderOnWith.of_tendsto`, `HolderWith.of_tendsto`: a pointwise limit of Hölder functions with
  a common constant is Hölder with that constant.
* `HolderOnWith.of_subset_closure`: a Hölder bound on `s` holds on every `t ⊆ closure s` at whose
  points the function is continuous within `s`.
* `HolderOnWith.exists_eqOn_holderOnWith_closure`: a function Hölder on `s` with a positive
  exponent and complete values extends to a function Hölder on the closure of `s`.
* `holderWith_zero_of_nnnorm_le`: a function bounded by `M` is Hölder of exponent zero with
  constant `2 M`.
* `TauCeti.exists_holderWith_tsum_of_rpow_mul_le`: for `0 < α < 1`, a series `∑ⱼ fⱼ` whose terms
  satisfy `‖fⱼ‖_∞ ≤ a 2^{-jα}` and are `b 2^{j(1-α)}`-Lipschitz is `α`-Hölder with constant
  `C (a + b)`.
* `IsCompact.exists_holderOnWith_thickening_and_norm_le`: a function which is Hölder on a ball
  around each point of a compact set `K` is Hölder with one constant, and bounded, on a thickening
  of `K`.
* `IsCompact.exists_holderOnWith_of_forall_holderOnWith_ball_inter`: Hölder bounds on the
  parts in a compact set `s` of balls around its points, proportional to a bound of the function,
  give a Hölder bound on `s` with a constant depending only on the balls and the weights.
* `le_mul_edist_rpow_iff`: between distinct points, a bound by a multiple of `edist x y ^ r` is a
  bound on the difference quotient.
* `eHolderNorm_le_iff`: `eHolderNorm r f ≤ C` if and only if the Hölder inequality holds with the
  extended constant `C`.
* `edist_le_eHolderNorm_mul`: the Hölder inequality holds with the Hölder seminorm as constant.
* `MemHolder.eHolderNorm_comp_le`, `MemHolder.nnHolderNorm_comp_le`: the Hölder seminorm of a
  composition of Hölder functions.
* `eHolderNorm_eq_iSup`, `eHolderNorm_eq_iSup_dist`: the Hölder seminorm is the supremum of the
  difference quotients.
* `TauCeti.eHolderNorm_of_subsingleton`, `TauCeti.eHolderNorm_eq_edist_div_of_forall_eq_or_eq`:
  the Hölder seminorm on a space with at most one point is `0`, and on a space with at most two
  points it is the single difference quotient.
* `nnHolderNorm_smul`: scalar homogeneity of Mathlib's `nnHolderNorm`, without assuming that the
  map is Hölder.
* `TauCeti.eHolderNorm_one_le_coe_iff`: `eHolderNorm 1 f ≤ K` if and only if `f` is
  `K`-Lipschitz.
* `TauCeti.lowerSemicontinuous_eHolderNorm`: the Hölder seminorm is lower semicontinuous for
  pointwise convergence.
* `Isometry.eHolderNorm_comp`, `TauCeti.eHolderNorm_star`: postcomposition with an isometry, such
  as an isometric star, does not change the Hölder seminorm.
* `TauCeti.eHolderNorm_mul_le`: the Leibniz estimate for the Hölder seminorm of a product.
* `TauCeti.holderWith_norm_rpow`: the cusp `x ↦ ‖x‖ ^ α` is `α`-Hölder with constant `1` for
  `α ≤ 1`.
-/

public section

open Set Filter Topology
open scoped NNReal ENNReal

/-- A Hölder bound stated with `dist` gives `HolderOnWith`, which is phrased with `edist`. This is
the converse of `HolderOnWith.dist_le`. -/
theorem HolderOnWith.of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- The difference of two Hölder functions on a set has the same exponent and the sum
of their Hölder constants. -/
theorem HolderOnWith.sub {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {C D r : ℝ≥0} {f g : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hg : HolderOnWith D r g s) :
    HolderOnWith (C + D) r (f - g) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  calc
    dist (f x - g x) (f y - g y) ≤ dist (f x) (f y) + dist (g x) (g y) :=
      dist_sub_sub_le _ _ _ _
    _ ≤ (C : ℝ) * dist x y ^ (r : ℝ) + (D : ℝ) * dist x y ^ (r : ℝ) :=
      add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
    _ = _ := by rw [NNReal.coe_add, add_mul]

/-- The negation of a function Hölder on `s` is Hölder on `s` with the same constant and
exponent. -/
theorem HolderOnWith.neg {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (hf : HolderOnWith C r f s) :
    HolderOnWith C r (-f) s := fun x hx y hy => by
  simpa only [Pi.neg_apply, edist_neg_neg] using hf x hx y hy

/-- The negation of a Hölder function is Hölder with the same constant and exponent. -/
theorem HolderWith.neg {X Y : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup Y]
    {C r : ℝ≥0} {f : X → Y} (hf : HolderWith C r f) : HolderWith C r (-f) :=
  holderOnWith_univ.1 ((hf.holderOnWith univ).neg)

/-- The difference of two `r`-Hölder functions is `r`-Hölder. Compare `MemHolder.add`. -/
theorem MemHolder.sub {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y] {r : ℝ≥0}
    {f g : X → Y} (hf : MemHolder r f) (hg : MemHolder r g) : MemHolder r (f - g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  -- `HolderWith` is `HolderOnWith` on `univ`, where `HolderOnWith.sub` applies.
  exact ⟨C + D, holderOnWith_univ.1 ((hC.holderOnWith univ).sub (hD.holderOnWith univ))⟩

/-- A function that agrees on `s` with a function Hölder on `s` is Hölder on `s`, with the same
constant and exponent. -/
theorem HolderOnWith.congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {C r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s) (h : EqOn f g s) :
    HolderOnWith C r g s := fun x hx y hy => by
  rw [← h hx, ← h hy]
  exact hf x hx y hy

/-- Two functions that are Hölder on `s` with a common exponent give a pair that is Hölder on `s`
with that exponent, with the larger of the two constants: the extended distance on a product is
the maximum of the distances of the components. -/
theorem HolderOnWith.prodMk {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace Z] {C D r : ℝ≥0} {f : X → Y} {g : X → Z} {s : Set X}
    (hf : HolderOnWith C r f s) (hg : HolderOnWith D r g s) :
    HolderOnWith (max C D) r (fun x => (f x, g x)) s := fun x hx y hy => by
  rw [Prod.edist_eq]
  exact max_le ((hf x hx y hy).trans (by gcongr; exact le_max_left C D))
    ((hg x hx y hy).trans (by gcongr; exact le_max_right C D))

/-- The sum of two functions that are Hölder on `s` with a common exponent is Hölder on `s`, with
the sum of the constants. Compare Mathlib's `HolderWith.add`. -/
theorem HolderOnWith.add {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {C C' r : ℝ≥0} {f g : X → Y} {s : Set X} (hf : HolderOnWith C r f s)
    (hg : HolderOnWith C' r g s) : HolderOnWith (C + C') r (f + g) s :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    simp only [Pi.add_apply, NNReal.coe_add]
    linarith [dist_add_add_le (f x) (g x) (f y) (g y), hf.dist_le hx hy, hg.dist_le hx hy]

/-- A scalar multiple `a • f` of a function that is Hölder on `s` is Hölder on `s`, with the
constant multiplied by `‖a‖₊`. Compare Mathlib's `HolderWith.smul`. -/
theorem HolderOnWith.smul {X Y 𝕜 : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 Y] [IsBoundedSMul 𝕜 Y] {C r : ℝ≥0} {f : X → Y}
    {s : Set X} (a : 𝕜) (hf : HolderOnWith C r f s) : HolderOnWith (C * ‖a‖₊) r (a • f) s :=
  HolderWith.restrict_iff.1 (hf.holderWith.smul a)

/-- The reciprocal of a function that is Hölder on `s` and bounded away from `0` there, by
`‖f x‖ ≥ m > 0`, is Hölder on `s` with the same exponent and constant `C / m ^ 2`. -/
theorem HolderOnWith.inv₀ {X 𝕜 : Type*} [PseudoMetricSpace X] [NormedDivisionRing 𝕜]
    {C r m : ℝ≥0} {f : X → 𝕜} {s : Set X} (hf : HolderOnWith C r f s) (hm : 0 < m)
    (hfm : ∀ x ∈ s, m ≤ ‖f x‖₊) : HolderOnWith (C / m ^ 2) r (fun x ↦ (f x)⁻¹) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hm' : (0 : ℝ) < m := hm
  have hmx : (m : ℝ) ≤ ‖f x‖ := hfm x hx
  have hmy : (m : ℝ) ≤ ‖f y‖ := hfm y hy
  have hx0 : f x ≠ 0 := norm_pos_iff.1 (hm'.trans_le hmx)
  have hy0 : f y ≠ 0 := norm_pos_iff.1 (hm'.trans_le hmy)
  rw [dist_eq_norm, inv_sub_inv' hx0 hy0]
  simp only [norm_mul, norm_inv, ← dist_eq_norm', NNReal.coe_div, NNReal.coe_pow]
  calc ‖f x‖⁻¹ * dist (f x) (f y) * ‖f y‖⁻¹
      ≤ (m : ℝ)⁻¹ * (C * dist x y ^ (r : ℝ)) * (m : ℝ)⁻¹ := by
        gcongr
        exact hf.dist_le hx hy
    _ = C / m ^ 2 * dist x y ^ (r : ℝ) := by
        field_simp

/-- A function that is Hölder on `s` and continuous within `s` at the points of `t ⊆ closure s`
is Hölder on `t` with the same constant and exponent: the Hölder inequality passes to the closure
of `s × s` by continuity within that product. -/
theorem HolderOnWith.of_subset_closure {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {C r : ℝ≥0} {f : X → Y} {s t : Set X} (h : HolderOnWith C r f s)
    (hts : t ⊆ closure s) (hf : ∀ x ∈ t, ContinuousWithinAt f s x) : HolderOnWith C r f t := by
  intro a ha b hb
  have hab : (a, b) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq]
    exact ⟨hts ha, hts hb⟩
  have h1 : ContinuousWithinAt (fun q : X × X => edist (f q.1) (f q.2)) (s ×ˢ s) (a, b) :=
    ((hf a ha).comp continuousWithinAt_fst mapsTo_fst_prod).edist
      ((hf b hb).comp continuousWithinAt_snd mapsTo_snd_prod)
  have h2 : Continuous fun q : X × X => (C : ℝ≥0∞) * edist q.1 q.2 ^ (r : ℝ) :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      (ENNReal.continuous_rpow_const.comp continuous_edist)
  exact ContinuousWithinAt.closure_le hab h1 h2.continuousWithinAt
    fun q hq => h q.1 hq.1 q.2 hq.2

namespace TauCeti

end TauCeti

namespace TauCeti

end TauCeti

namespace TauCeti

end TauCeti
