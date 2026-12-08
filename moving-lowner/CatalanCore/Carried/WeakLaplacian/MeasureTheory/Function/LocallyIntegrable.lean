/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Local integrability

Local integrability on an open set is equivalent to local integrability on every open subdomain
whose closure is compact and contained in the original set. This form is useful when a proof can be
localized to relatively compact subdomains.

For a right-translation-invariant measure on an additive group with continuous addition,
local integrability is preserved by translating a function onto any set whose translate stays
inside the original domain. Likewise, for an additive Haar measure on a finite-dimensional real
vector space, it is preserved by a nonzero dilation, and more generally by a linear change of
variables, onto any set whose image stays inside the original domain. For such a measure local
integrability does not depend on the choice of the Haar measure, since any two differ by a finite
positive factor.

In an order with compact closed intervals, a function locally integrable on `[a, ∞)` is
integrable on every interval `(a, b]`.

On a space with continuous addition and zero, a locally integrable function on an open set agrees
with a globally integrable one on any compact subset and on all sufficiently small translates of it.

Pointwise suprema and infima of locally integrable functions are locally integrable in a
normed lattice with solid norm, and finite sums of functions locally integrable on a set are
locally integrable on it.

Local integrability on the trace `U ∩ s` of a closed set on an open set is local integrability on
`U` for the measure restricted to `s`.

A function locally integrable on `s` up to the closure of a null-measurable set `t`, cut off to
`t`, is locally integrable on `s` (`MeasureTheory.LocallyIntegrableOn.indicator_of_closure`).

A function locally integrable on `s` stays so after multiplication by a measurable factor that is
bounded where the function does not vanish
(`MeasureTheory.LocallyIntegrableOn.bdd_mul_of_ne_zero`), and an integer-valued function locally
integrable on `s` has support of finite measure in the compact subsets of `s`
(`MeasureTheory.LocallyIntegrableOn.measure_setOf_intCast_ne_zero_inter_ne_top`).

Pairing a locally integrable function with a fixed vector in an inner product space gives a
locally integrable scalar function, as Mathlib records for `Integrable` and `MemLp`.

For a locally finite measure, Lipschitz postcomposition preserves local integrability on any
set, without a condition on the value of the outer map at zero.

An `Lᵖ` function for a locally finite restriction of a measure to a set, with `1 ≤ p`, is locally
integrable on that set.

Likewise, a function locally integrable on `s` times a continuous function whose compact support
lies in `s`, on either side, is integrable on the whole space, and applying a field of continuous
linear maps that is continuous on a locally closed set `s` to a function locally integrable on `s`
keeps it locally integrable on `s`, as does applying a locally integrable field of operators to a
continuous function. On the whole space, applying a continuous field of operators to a locally
integrable function keeps it locally integrable. Applying a field of operators integrable on a
set `s` to a function continuous on a compact set of full measure for `μ.restrict s` keeps it
integrable on `s`, as does applying a field of operators continuous on such a compact set to a
function integrable on `s`; in a Hausdorff space this applies to `s` compact itself.

A function continuous on a compact set is bounded there, so for a measure finite on compact sets
it lies in every `Lᵖ` on each measurable subset of that compact set. On a compact space, an
integrable function therefore stays integrable after multiplication by a continuous function.
In particular, the squared norm of a continuous compactly supported function is integrable, and so
is the product of a continuous function whose compact support lies in a set `U` with a
function continuous on `U`, as are the coordinatewise pairing `∑ₖ gₖ fₖ` and the weighted squared
length `h ∑ₖ fₖ²` of a continuous family of coordinate vectors `f` compactly supported in `U`, for
`g` and `h` continuous on `U`.

For a locally finite measure, the indicator of a constant on a set that is null-measurable for
the restriction of the measure to `s` is locally integrable on `s`.

A real function with values in `[0, 1]` almost everywhere on a set `s`, and almost everywhere
strongly measurable for the restriction of the measure to `s`, agrees almost everywhere there with a
function that is locally integrable on the whole space and everywhere `[0, 1]`-valued: clamp a
globally strongly measurable representative to `[0, 1]`. The set `s` needs no measurability.

## Main declarations

* `MeasureTheory.LocallyIntegrableOn.comp_add_right_of_mapsTo`: translation onto a smaller set
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.comp_continuousLinearEquiv_of_mapsTo`: a linear change of
  variables onto a smaller set preserves local integrability for an additive Haar measure.
* `MeasureTheory.LocallyIntegrableOn.comp_smul_of_mapsTo`: in particular, so does a nonzero
  dilation.
* `MeasureTheory.LocallyIntegrableOn.smul_measure`: multiplying the measure by a finite constant
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.of_isAddHaarMeasure`: on a locally compact second-countable
  group, local integrability for one additive Haar measure gives it for every other.
* `MeasureTheory.LocallyIntegrableOn.exists_integrable_eqOn_add_of_isCompact`: localization to
  a compact set and its small translates by a globally integrable function.
* `MeasureTheory.LocallyIntegrableOn.integrableOn_Ioc_of_Ici`: local integrability on `[a, ∞)`
  gives integrability on every `(a, b]`.
* `MeasureTheory.locallyIntegrableOn_iff_forall_isCompact_closure`: characterization by
  relatively compact open subdomains.
* `MeasureTheory.locallyIntegrableOn_indicator_const`: the indicator of a constant on a
  null-measurable set is locally integrable.
* `MeasureTheory.LocallyIntegrableOn.indicator_of_isClosed`: local integrability of relative
  zero extension when the support avoids the added boundary.
* `MeasureTheory.LocallyIntegrableOn.integrable_smul_right_of_hasCompactSupport`: a function
  locally integrable on `s`, scaling a function with compact support in `s` that is continuous on
  its support, is integrable.
* `MeasureTheory.LocallyIntegrableOn.integrable_inner_left_of_hasCompactSupport`: a function
  locally integrable on `s`, paired with a vector field with compact support in `s` that is
  continuous on its support, is integrable.
* `MeasureTheory.LocallyIntegrableOn.continuousOn_smul_of_isOpen`: a function locally integrable
  on an open set, times a function continuous on it, is locally integrable on it.
* `MeasureTheory.IntegrableOn.clm_apply_continuousOn_of_ae_mem`: a field of operators integrable
  on a set `s`, applied to a function continuous on a compact set of full measure for
  `μ.restrict s`, is integrable on `s`.
* `MeasureTheory.IntegrableOn.continuousOn_clm_apply_of_ae_mem`: a field of operators continuous
  on a compact set of full measure for `μ.restrict s`, applied to a function integrable on `s`, is
  integrable on `s`.
* `MeasureTheory.locallyIntegrableOn_finsetSum`: finite sums preserve local integrability on a
  set.
* `MeasureTheory.LocallyIntegrable.inner_const`: pairing with a fixed vector preserves local
  integrability.
* `MeasureTheory.LocallyIntegrable.indicator₀`: restriction to a null-measurable set preserves
  local integrability.
* `MeasureTheory.LocallyIntegrableOn.bdd_mul_of_ne_zero`: a factor bounded on the support
  preserves local integrability.
* `MeasureTheory.LocallyIntegrableOn.measure_setOf_intCast_ne_zero_inter_ne_top`: an integer-valued
  locally integrable function has support of finite measure in compact subsets.
* `MeasureTheory.Lp.locallyIntegrableOn`: an `Lᵖ` function on a set, with `1 ≤ p`, is locally
  integrable on it.
* `ContinuousOn.memLp_restrict_of_subset_isCompact`: a function continuous on a compact set is in
  every `Lᵖ` on its measurable subsets.
* `Continuous.integrable_of_support_subset_isCompact`: a continuous function supported in a
  compact set is integrable, without a separation assumption on the domain.
* `Continuous.integrable_norm_sq_of_hasCompactSupport`: the squared norm of a continuous
  compactly supported function is integrable.
* `Continuous.integrable_sq_of_hasCompactSupport` and
  `ContDiff.integrable_deriv_sq_of_hasCompactSupport`: the square of a continuous compactly
  supported real function, and of the derivative of a `C¹` compactly supported function on `ℝ`,
  is integrable.
* `Continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport`: the same after multiplying by
  the square of a continuous real weight.
* `Continuous.integrable_mul_of_continuousOn`: a continuous function compactly supported in
  a set `U`, times a function continuous on `U`, is integrable.
* `Continuous.integrable_smul_of_continuousOn`: the same for a scalar multiple of a continuous
  compactly supported function by a function continuous on `U`, with `U` not required to be open.
* `Continuous.integrable_clm_apply_of_continuousOn`: the same for a continuous compactly
  supported function to which an operator family continuous on `U` is applied.
* `Continuous.integrable_sum_mul_of_continuousOn` and
  `Continuous.integrable_mul_sum_sq_of_continuousOn`: the same for the coordinatewise pairing of a
  family of coordinate vectors continuous on `U` with a continuous one compactly supported in `U`,
  and for the squared length of the latter weighted by a function continuous on `U`.

A function locally integrable for a measure `ν` becomes locally integrable for any measure `ρ`
dominating `ν`, when `ν` has a Lebesgue decomposition with respect to `ρ`, after multiplication
by the Radon–Nikodym derivative `dν/dρ` (`locallyIntegrable_toReal_rnDeriv_smul`).

## Attribution

The characterization uses Mathlib's `exists_open_between_and_isCompact_closure`
to find relatively compact open neighborhoods of individual points.
Compact localization adapts Mathlib's `LocallyIntegrable.integrableOn_nhds_isCompact` to
an open domain and uses `compact_open_separated_add_right` for the translation neighborhood.
Dilation rests on Mathlib's `map_addHaar_smul`, which computes the image of a Haar measure.
A factor continuous on a compact set keeps an integrable function integrable when the function
vanishes off that set (`MeasureTheory.integrable_continuousOn_smul_of_forall_notMem_eq_zero`).
-/

public section

open MeasureTheory Set TopologicalSpace

namespace MeasureTheory.LocallyIntegrableOn

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [IsOrderedAddMonoid F]
  {μ : Measure X} {s : Set X} {f g : X → F}

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

/-- A finite sum of functions locally integrable on a set is locally integrable on it. This is the
local form of `MeasureTheory.locallyIntegrable_finsetSum`. -/
theorem locallyIntegrableOn_finsetSum {X F ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {s : Set X} (t : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ t, LocallyIntegrableOn (f i) s μ) :
    LocallyIntegrableOn (fun x => ∑ i ∈ t, f i x) s μ := by
  simpa only [← Finset.sum_apply] using Finset.sum_induction f
    (fun g => LocallyIntegrableOn g s μ) (fun _ _ => LocallyIntegrableOn.add)
    (fun _ _ => ⟨univ, Filter.univ_mem, integrableOn_zero⟩) hf

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [MeasurableSpace E] [AddGroup E] [TopologicalSpace E]
  [ContinuousAdd E] [BorelSpace E]
  [TopologicalSpace F] [ContinuousENorm F] {mu : Measure E} [mu.IsAddRightInvariant]
  {Omega V : Set E} {u : E → F} {h : E}

end MeasureTheory

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ESeminormedAddMonoid F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Set E} {u : E → F} {R : ℝ}

end MeasureTheory

namespace MeasureTheory

end MeasureTheory

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section RelativelyCompactSubdomains

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
  [LocallyCompactSpace X] [RegularSpace X] {f : X → ε} {Ω : Opens X}

end RelativelyCompactSubdomains

end MeasureTheory

namespace MeasureTheory.LocallyIntegrableOn

section CompactLocalization

open Filter Topology

variable {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [AddZeroClass E]
  [ContinuousAdd E] [OpensMeasurableSpace E] [TopologicalSpace F]
  [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {μ : Measure E} {u : E → F} {s K : Set E}

end CompactLocalization

section OrderIntervals

variable {X ε : Type*} [MeasurableSpace X] [TopologicalSpace X] [Preorder X] [CompactIccSpace X]
  [TopologicalSpace ε] [ContinuousENorm ε] [PseudoMetrizableSpace ε] {μ : Measure X} {f : X → ε}
  {a : X}

end OrderIntervals

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

section RelativeExtension

variable [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X]
  {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F] [PseudoMetrizableSpace F]
  {f : X → F} {s t K : Set X}

end RelativeExtension

section ClosureCutoff

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : X → ε} {s t : Set X}

end ClosureCutoff

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

variable {X 𝕜 E : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {f : X → E}

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrable

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrableOn

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} {s : Set X}

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.Lp

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {μ : Measure X} {s : Set X} [IsLocallyFiniteMeasure (μ.restrict s)] [NormedAddCommGroup E]
  {p : ENNReal}

/-- An `Lᵖ` function on `s`, for `1 ≤ p` and a measure whose restriction to `s` is locally finite,
is locally integrable on `s`. -/
theorem locallyIntegrableOn (g : Lp E p (μ.restrict s)) (hp : 1 ≤ p) :
    LocallyIntegrableOn g s μ := by
  intro x _
  obtain ⟨U, hU, hgU⟩ := ((Lp.memLp g).locallyIntegrable hp) x
  refine ⟨s ∩ U, inter_mem_nhdsWithin s hU, ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (inter_subset_left (s := s) (t := U))]
  exact Integrable.mono_measure hgU (Measure.restrict_mono inter_subset_right le_rfl)

end MeasureTheory.Lp

section ContinuousOn

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]

end ContinuousOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X A B : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup A] [NormedAddCommGroup B]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {s : Set X} {u : X → A}
  {g : A → B} {C : NNReal}

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {μ : Measure X} {s : Set X} {f : X → 𝕜} {g : X → E}

/-- If `f` is locally integrable on `s` and `g` has compact support contained in `s` and is
continuous on that support, then `f • g` is integrable. This is the relative form of Mathlib's
`LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`, which asks `g` to be continuous
everywhere. -/
theorem integrable_smul_right_of_hasCompactSupport (hf : LocallyIntegrableOn f s μ)
    (hg : ContinuousOn g (tsupport g)) (h'g : HasCompactSupport g) (hgs : tsupport g ⊆ s) :
    Integrable (fun x ↦ f x • g x) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g) ?_
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  -- On its compact support, `g` is bounded and a.e. strongly measurable.
  have hm := (isClosed_tsupport g).measurableSet
  obtain ⟨C, hC⟩ := h'g.isCompact.exists_bound_of_continuousOn hg
  exact (hf.integrableOn_compact_subset hgs h'g).smul_bdd C
    (hg.aestronglyMeasurable_of_isCompact h'g.isCompact hm) (ae_restrict_of_forall_mem hm hC)

/-- If `f` is locally integrable on `s` and `g` has compact support contained in `s` and is
continuous on that support, then `g • f` is integrable. This is the relative form of Mathlib's
`LocallyIntegrable.integrable_smul_left_of_hasCompactSupport`, which asks `g` to be continuous
everywhere. -/
theorem integrable_smul_left_of_hasCompactSupport {f : X → E} {g : X → 𝕜}
    (hf : LocallyIntegrableOn f s μ) (hg : ContinuousOn g (tsupport g))
    (h'g : HasCompactSupport g) (hgs : tsupport g ⊆ s) : Integrable (fun x ↦ g x • f x) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g) ?_
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  -- On its compact support, `g` is bounded and a.e. strongly measurable.
  have hm := (isClosed_tsupport g).measurableSet
  obtain ⟨C, hC⟩ := h'g.isCompact.exists_bound_of_continuousOn hg
  exact (hf.integrableOn_compact_subset hgs h'g).bdd_smul C
    (hg.aestronglyMeasurable_of_isCompact h'g.isCompact hm) (ae_restrict_of_forall_mem hm hC)

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.IntegrableOn

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {μ : Measure X} {s K : Set X} {f : X → F} {A : X → F →L[𝕜] G}

end MeasureTheory.IntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X 𝕜 E : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {μ : Measure X} {s : Set X}

open scoped InnerProductSpace

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrableOn

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] [LocallyCompactSpace X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {μ : Measure X} {s : Set X}

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory.LocallyIntegrable

variable {X 𝕜 F G : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [T2Space X] [LocallyCompactSpace X] [NontriviallyNormedField 𝕜] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {μ : Measure X}

end MeasureTheory.LocallyIntegrable

namespace MeasureTheory.LocallyIntegrableOn

variable {X E 𝕜 : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedRing 𝕜] [SecondCountableTopologyEither X 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] {μ : Measure X} {s : Set X} {f : X → E} {g : X → 𝕜}

end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory

section CompactlySupportedSmul

variable {E F 𝕜 : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [T2Space E] [NormedAddCommGroup F] [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  [SecondCountableTopologyEither E 𝕜] {μ : Measure E}

end CompactlySupportedSmul

section RadonNikodym

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

end RadonNikodym

end MeasureTheory
