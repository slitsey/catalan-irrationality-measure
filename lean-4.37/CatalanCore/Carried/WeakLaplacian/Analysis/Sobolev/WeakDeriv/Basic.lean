/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- This import is public: `TestFunction` supplies `𝓓(Ω, ℝ)`, `Opens`, `lineDeriv`,
-- `LocallyIntegrableOn` and the Bochner integral `∫ … ∂μ` appearing in every statement below.
public import Mathlib.Analysis.Distribution.TestFunction
-- The next two imports are private: integration by parts is used only to prove that a classical
-- derivative is a weak one, and the injectivity of locally integrable functions into distributions
-- only to prove uniqueness, so downstream importers pay for neither.
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.Distribution
-- This import is private: `locallyIntegrableOn_finsetSum` is used only inside the proof of
-- `HasWeakFDerivOn.locallyIntegrableOn_deriv`.
import CatalanCore.Carried.WeakLaplacian.MeasureTheory.Function.LocallyIntegrable
-- This import is private: the inverse Riesz map `toDualSymmL` is used only inside the proof of
-- `HasWeakFDerivOn.locallyIntegrableOn_gradient`.
import CatalanCore.Carried.WeakLaplacian.Analysis.InnerProductSpace.Dual
-- This import is public: directional derivatives of test functions vanish off their support
-- (`TauCeti.lineDeriv_of_notMem_tsupport`), which the files building on this one also use.
public import CatalanCore.Carried.WeakLaplacian.Analysis.Calculus.LineDeriv.Basic
-- This import is public: `Gradient` supplies the `∇` of the weak derivative of a test function
-- below, together with the Riesz correspondence `innerSL` in which that statement is phrased.
public import Mathlib.Analysis.Calculus.Gradient.Basic
-- This import is public: `Module.Basis` appears in the hypothesis of
-- `Module.Basis.hasWeakFDerivOn_of_forall`.
public import Mathlib.LinearAlgebra.Basis.Defs
-- This import is private: the standard orthonormal basis is used only inside the proof of
-- `HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg`.
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit true

/-!
# Weak derivatives on an open set

The Sobolev spaces `W^{k,p}(Ω)` of a domain (`TauCeti.W1p`, `TauCeti.Wkp`) are built out of *weak*
derivatives, rather than out of Mathlib's whole-space Bessel-potential scale. This file supplies
the underlying differentiation notion: for an open set `Ω` in a real normed space `E`, a measure
`μ` on `E`, functions `u, u' : E → F` and a direction `v : E`,

`TauCeti.HasWeakLineDerivOn μ Ω u u' v`

says that the codomain `F` is complete, that `u` and `u'` are locally integrable on `Ω`, and that

`∫ (∂_v φ) • u ∂μ = - ∫ φ • u' ∂μ`

for every test function `φ ∈ 𝓓(Ω, ℝ)`; for the intended `μ`, an additive Haar measure, this says
that `u'` represents the distributional derivative `∂_v u` on `Ω` (see *The measure* below). The
bundled test-function type `TestFunction` of `Mathlib/Analysis/Distribution/TestFunction.lean` is
the class of admissible `φ`, so the test objects are exactly the distributional ones;
`TauCeti.hasWeakLineDerivOn_iff` restates the identity in terms of unbundled smooth compactly
supported functions when that is more convenient.

Assembling the directions gives `TauCeti.HasWeakFDerivOn μ Ω u U` for a candidate weak derivative
`U : E → E →L[ℝ] F`, the object whose `Lᵖ` integrability cuts out `W^{1,p}(Ω)`.

Two facts make the notion usable, and both are proved here.

* **Uniqueness.** When `E` is finite-dimensional and carries its Borel σ-algebra, two weak
  derivatives of the same function in the same direction agree almost everywhere on `Ω`, for every
  `μ` (`TauCeti.HasWeakLineDerivOn.ae_eq` and `TauCeti.HasWeakFDerivOn.ae_eq`). This is the
  fundamental lemma of the calculus of variations, consumed from Mathlib as the injectivity of
  the embedding of locally integrable functions into distributions
  (`Distribution.ofFun_injective`). Finite dimension cannot be dropped: in
  infinite dimension every test function is `0`, so for a complete `F` any two functions locally
  integrable on `Ω` are weak derivatives of any `u` locally integrable on `Ω`.
* **Consistency.** For an additive Haar measure `μ` on a finite-dimensional `E` with its Borel
  σ-algebra, a classical derivative that is locally integrable on `Ω` is a weak derivative
  (`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`, `TauCeti.hasWeakFDerivOn_of_differentiableOn`),
  by integration by parts. Differentiability alone is not enough: local integrability of `u` and
  of its derivative is part of what it means to have a weak derivative. Local integrability of the
  derivative is a hypothesis of both theorems and of the comparison theorems
  `TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and `TauCeti.HasWeakFDerivOn.ae_eq_fderiv`. Local
  integrability of `u` is a hypothesis of `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` only:
  `TauCeti.hasWeakFDerivOn_of_differentiableOn` derives it from the continuity of `u`, and the
  comparison theorems take it from the weak derivative they are given.
  Together with uniqueness this pins the notion down: on a `C¹` function whose derivative is
  locally integrable on `Ω`, the weak derivative is the classical one almost everywhere.

Nothing here assumes that `Ω` is bounded or that its boundary is regular: the weak derivative is a
purely interior notion, and boundary hypotheses enter only with traces and extensions.

## Local integrability

`LocallyIntegrableOn u Ω μ` and `LocallyIntegrableOn u' Ω μ` are part of the definition rather
than side hypotheses on the theorems. That is the textbook statement — a weak derivative is a
relation between two members of `L¹_loc(Ω)` — and in Lean it also guards against junk values:
`MeasureTheory.integral` is `0` on a function that is not integrable, so without these conjuncts
the bare integration-by-parts identity could hold merely because its integrals take that junk
value. When open sets are measurable (`[OpensMeasurableSpace E]`, implied by `[BorelSpace E]`),
local integrability on `Ω` makes both integrands integrable for every test function
(`TestFunction.integrable_smul` and `TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn`),
so neither side of the identity is a junk value. For an arbitrary σ-algebra on `E` the guard is
weaker: a test function need not be measurable, and its integrals can again be junk. Mathlib
guards the same corner in `TestFunction.integralAgainstBilinCLM`, which pairs against a function
only when it is locally integrable on `Ω` and is the zero map otherwise.

The components are projected out by `TauCeti.HasWeakLineDerivOn.completeSpace`,
`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`,
`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv` and
`TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul`, so a proof never has to
unfold the definition.

## The codomain

`CompleteSpace F` is a component of the definition, for the same reason local integrability is.
`MeasureTheory.integral` is *defined* to be `0` on an incomplete codomain, so for an incomplete
`F` the identity above would read `0 = -0` and the predicate would degenerate into local
integrability of `u` and `u'`, making every locally integrable function a weak derivative of every
other. Carrying completeness makes the predicate say what its name claims for every `F`, and
`TauCeti.HasWeakLineDerivOn.completeSpace` recovers the instance — usually as
`have := h.completeSpace` — so the results that consume it, such as the fundamental lemma of the
calculus of variations behind `TauCeti.HasWeakLineDerivOn.ae_eq`, get it from the hypothesis.

## The measure

The defining identity is *not* the distributional derivative for an arbitrary `μ`, and is not
advertised as one. Integrating against `μ` produces the adjoint of `∂_v` relative to `μ`: for a
weighted `μ = volume.withDensity w`, the identity reads `∂_v (w • u) = w • u'` in the sense of
distributions, a condition on `u` and `u'` in which the weight cannot be cancelled: it constrains
`w • u'`, not `u'`, so a constant `u` need not have weak derivative `0`. When `μ` is an additive
Haar measure on a finite-dimensional `E` with its Borel σ-algebra, hence a positive multiple of
Lebesgue measure, the identity says that `u'` represents `∂_v u` as a distribution on `Ω`, and
that is the `μ` out of which `W^{k,p}(Ω)` will be built. This condition is sufficient, not
necessary: the relation only sees `μ` on `Ω` (when open sets are measurable, `μ.restrict Ω`
defines the same relation as `μ`), so Lebesgue measure restricted to `Ω = (0, 1)`, which is not
translation invariant, also gives the usual weak derivative on `(0, 1)`.

Accordingly `[μ.IsAddHaarMeasure]` is a hypothesis of every result below that ties the notion to
the classical derivative: `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`,
`TauCeti.hasWeakLineDerivOn_const`, `TauCeti.hasWeakFDerivOn_of_differentiableOn`,
`TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and `TauCeti.HasWeakFDerivOn.ae_eq_fderiv`. It is
carried by those results rather than built into the definition, following Mathlib's own treatment
of `MeasureTheory.convolution`, whose definition takes a bare `μ` and whose group-invariance
hypotheses sit on the lemmas that need them: locality, linearity and almost-everywhere uniqueness
are true of the adjoint relation for every `μ`, and stating them for a Haar measure only would
weaken them for no gain.

## Main declarations

* `TauCeti.HasWeakLineDerivOn`: `u'` is a weak derivative of `u` in the direction `v` on `Ω`,
  relative to `μ`.
* `TauCeti.HasWeakFDerivOn`: `U` is a weak (Fréchet) derivative of `u` on `Ω`.
* `TauCeti.HasWeakLineDerivOn.completeSpace`, `TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`,
  `TauCeti.HasWeakLineDerivOn.locallyIntegrableOn_deriv` and
  `TauCeti.HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul`: the components of the
  definition.
* `TauCeti.HasWeakFDerivOn.locallyIntegrableOn_deriv`: in finite dimension, a weak Fréchet
  derivative is locally integrable as an operator-valued function.
* `TauCeti.hasWeakLineDerivOn_iff`: the unbundled restatement of the defining identity.
* `TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn`: the integrability fact, next to
  Mathlib's `TestFunction.integrable_smul`, that makes the defining integrals honest.
* `TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn`: the same fact with the derivative of
  the test function written as `fderiv`.
* `TauCeti.setIntegral_smul_eq_integral_smul` and
  `TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul`: a test function on `Ω` and its
  directional derivative vanish off `Ω`, so the defining integrals may equivalently be taken over
  `Ω`.
* `TauCeti.HasWeakLineDerivOn.mono` and `TauCeti.HasWeakFDerivOn.mono`: a weak derivative on `Ω`
  is one on every smaller open set.
* `TauCeti.HasWeakLineDerivOn.congr_ae` and `.congr_ae_deriv`, together with their
  `TauCeti.HasWeakFDerivOn` counterparts: the notion only sees the function and its weak
  derivative up to almost-everywhere equality on `Ω`.
* `TauCeti.HasWeakLineDerivOn.indicator` and `TauCeti.HasWeakFDerivOn.indicator`: extending a
  function and its weak derivative by zero off `Ω` preserves the weak derivative on `Ω`.
* `TauCeti.hasWeakLineDerivOn_zero` and `TauCeti.hasWeakFDerivOn_zero`: the zero function has
  weak derivative `0`.
* `TauCeti.HasWeakLineDerivOn.add`, `.neg`, `.sub`, `.const_smul`, `.sum` and their
  `TauCeti.HasWeakFDerivOn` counterparts: linearity in the function.
* `TauCeti.HasWeakFDerivOn.prodMk`: the pair of two weakly differentiable maps is weakly
  differentiable, with the paired derivative.
* `TauCeti.HasWeakLineDerivOn.clm_comp` and `TauCeti.HasWeakFDerivOn.clm_comp`: a continuous
  linear map on the codomain passes through the weak derivative, which is how a vector-valued weak
  derivative is read off its scalar components.
* `TauCeti.HasWeakLineDerivOn.integral_inner_lineDeriv_eq_neg`: the defining identity tested
  against a test function valued in a finite-dimensional real inner product space,
  `∫ ⟪∂_v φ, u⟫ = -∫ ⟪φ, u'⟫`.
* `TauCeti.HasWeakLineDerivOn.add_direction`, `.smul_direction`, `.sum_direction` and
  `TauCeti.hasWeakLineDerivOn_zero_direction`: linearity in the direction, which is what makes
  the `TauCeti.HasWeakFDerivOn` packaging the right one.
* `Module.Basis.hasWeakFDerivOn_of_forall`: a candidate weak derivative need only be checked in
  the directions of a basis.
* `TauCeti.contDiffOn_sum_innerSL_and_hasWeakFDerivOn`: `Cᵏ` weak derivatives along an orthonormal
  basis assemble into a `Cᵏ` weak Fréchet derivative.
* `TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingleton` and
  `TauCeti.HasWeakLineDerivOn.hasWeakFDerivOn_toSpanSingletonLIE_compLp`: on `ℝ`, a weak line
  derivative in direction `1` lifts to a weak Fréchet derivative (and via `compLp` for an `Lᵖ`
  derivative).
* `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` and
  `TauCeti.hasWeakFDerivOn_of_differentiableOn`: for an additive Haar measure `μ` on a
  finite-dimensional `E` with its Borel σ-algebra and a complete `F`, a function with a classical
  derivative at every point of `Ω` whose classical derivative is locally integrable on `Ω` (for
  `TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt`, the function `u` as well) has it as a weak
  derivative.
* `ContDiffOn.hasWeakFDerivOn_fderiv`: for an additive Haar measure on a finite-dimensional `E`
  with its Borel σ-algebra and a complete `F`, a `C¹` function on `Ω` has its classical derivative
  as weak derivative.
* `TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul`: for a complete `F`, any `μ` and
  functions `u` and `U` that are locally integrable on the whole space, integration by parts on
  the whole space against every smooth function with compact support makes `U` a weak derivative
  of `u` on every open set, which is how a function with an integrable singularity, such as a
  fundamental solution, is shown to be weakly differentiable.
* `TauCeti.hasWeakLineDerivOn_const`: against an additive Haar measure on a finite-dimensional
  `E` with its Borel σ-algebra and for complete `F`, a constant has weak derivative `0`.
* `TauCeti.HasWeakFDerivOn.locallyIntegrableOn_gradient`: in finite dimension, a weak gradient is
  locally integrable on `Ω`.
* `TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn`: for an additive Haar measure on a
  finite-dimensional inner product space `E` with its Borel σ-algebra, a `C¹` function on `Ω` has
  weak derivative the linear functional represented by its gradient.
* `TauCeti.hasWeakFDerivOn_testFunction`: under the same assumptions, a test function has weak
  derivative the linear functional represented by its gradient.
* `TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient`: the gradient of a test
  function vanishes off its support, so pairings with it may be integrated over any set
  containing it.
* `TauCeti.HasWeakLineDerivOn.ae_eq` and `TauCeti.HasWeakFDerivOn.ae_eq`: for a
  finite-dimensional `E` with its Borel σ-algebra, uniqueness almost everywhere on `Ω`.
* `TauCeti.HasWeakLineDerivOn.ae_eq_zero_of_isOpen`: under the same assumptions, a weak line
  derivative vanishes almost everywhere on an open set where the function does.
* `TauCeti.HasWeakFDerivOn.ae_apply_eq_zero_of_notMem_tsupport`: in particular, a weak
  derivative vanishes almost everywhere on `Ω` off the support of the function.
* `TauCeti.HasWeakLineDerivOn.ae_eq_lineDeriv` and `TauCeti.HasWeakFDerivOn.ae_eq_fderiv`: for an
  additive Haar measure on a finite-dimensional `E` with its Borel σ-algebra, where the classical
  derivative exists and is locally integrable on `Ω`, the weak one agrees with it almost
  everywhere.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {v : E}

/-! ### The definitions -/

section Defs

variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- `HasWeakLineDerivOn μ Ω u u' v` says that `u'` is a **weak derivative** of `u` in the
direction `v` on the open set `Ω`, relative to the measure `μ`: the codomain `F` is complete, both
functions are locally integrable on `Ω`, and the integration-by-parts identity

`∫ (∂_v φ) • u ∂μ = - ∫ φ • u' ∂μ`

holds for every test function `φ : 𝓓(Ω, ℝ)`, that is, for every smooth `φ : E → ℝ` whose support
is compact and contained in `Ω`.

Local integrability and completeness of `F` are part of the definition because without them the
identity is a statement about junk-valued integrals — `MeasureTheory.integral` is `0` on a
non-integrable function, and `0` outright on an incomplete codomain — and would be satisfied by
pairs that are not weakly differentiable at all; see the module docstring. They are recovered by
`TauCeti.HasWeakLineDerivOn.locallyIntegrableOn`, `.locallyIntegrableOn_deriv` and
`.completeSpace`, the last of which is how a proof gets the `CompleteSpace F` instance.

For the intended `μ`, an additive Haar measure on a finite-dimensional `E` with its Borel
σ-algebra, this says exactly that `u'` represents the distributional derivative `∂_v u` on `Ω`,
and `[μ.IsAddHaarMeasure]` on such an `E` is the hypothesis of every result identifying the two
(`TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt` and `TauCeti.hasWeakLineDerivOn_const` among
them). For a `μ` that is not translation invariant the
identity is instead the adjoint of `∂_v` relative to `μ` — with a weight `w` it describes
`∂_v (w • u)`, so a constant need not have weak derivative `0`; see the module docstring. -/
def HasWeakLineDerivOn (μ : Measure E) (Ω : Opens E) (u u' : E → F) (v : E) : Prop :=
  CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ LocallyIntegrableOn u' Ω μ ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ = -∫ x, (φ : E → ℝ) x • u' x ∂μ

/-- The codomain of a weak derivative is complete; use as `have := h.completeSpace`. -/
theorem HasWeakLineDerivOn.completeSpace (h : HasWeakLineDerivOn μ Ω u u' v) :
    CompleteSpace F := h.1

/-- A function that has a weak derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakLineDerivOn.locallyIntegrableOn (h : HasWeakLineDerivOn μ Ω u u' v) :
    LocallyIntegrableOn u Ω μ := h.2.1

/-- A weak derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakLineDerivOn.locallyIntegrableOn_deriv (h : HasWeakLineDerivOn μ Ω u u' v) :
    LocallyIntegrableOn u' Ω μ := h.2.2.1

/-- The integration-by-parts identity defining a weak derivative. -/
theorem HasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul
    (h : HasWeakLineDerivOn μ Ω u u' v) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ = -∫ x, (φ : E → ℝ) x • u' x ∂μ := h.2.2.2 φ

/-- `HasWeakFDerivOn μ Ω u U` says that `U : E → E →L[ℝ] F` is a **weak (Fréchet) derivative** of
`u` on the open set `Ω`: for every direction `v`, the function `x ↦ U x v` is a weak derivative of
`u` in the direction `v`. In particular `F` is complete and `u` and each `x ↦ U x v` are locally
integrable on `Ω`.

Requiring `u` and `U` to be `Lᵖ` on `Ω` is what cuts out the first-order Sobolev space
`W^{1,p}(Ω)`. -/
def HasWeakFDerivOn (μ : Measure E) (Ω : Opens E) (u : E → F) (U : E → E →L[ℝ] F) : Prop :=
  ∀ v : E, HasWeakLineDerivOn μ Ω u (fun x => U x v) v

/-- The codomain of a weak Fréchet derivative is complete; use as `have := h.completeSpace`. -/
theorem HasWeakFDerivOn.completeSpace {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    CompleteSpace F := (h 0).completeSpace

/-- A function that has a weak Fréchet derivative on `Ω` is locally integrable on `Ω`. -/
theorem HasWeakFDerivOn.locallyIntegrableOn {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    LocallyIntegrableOn u Ω μ := (h 0).locallyIntegrableOn

/-- A weak derivative on `Ω` is a weak derivative on every smaller open set: weak
differentiability is a local notion. -/
theorem HasWeakLineDerivOn.mono {Ω' : Opens E} (h : HasWeakLineDerivOn μ Ω u u' v) (hΩ : Ω' ≤ Ω) :
    HasWeakLineDerivOn μ Ω' u u' v :=
  ⟨h.completeSpace, h.locallyIntegrableOn.mono_set hΩ, h.locallyIntegrableOn_deriv.mono_set hΩ,
    fun φ => h.integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩⟩

/-- A weak Fréchet derivative on `Ω` is one on every smaller open set. -/
theorem HasWeakFDerivOn.mono {U : E → E →L[ℝ] F} {Ω' : Opens E} (h : HasWeakFDerivOn μ Ω u U)
    (hΩ : Ω' ≤ Ω) : HasWeakFDerivOn μ Ω' u U := fun v => (h v).mono hΩ

/-- Every direction of a weak Fréchet derivative is a weak directional derivative. -/
theorem HasWeakFDerivOn.hasWeakLineDerivOn {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (v : E) : HasWeakLineDerivOn μ Ω u (fun x => U x v) v := h v

/-- In finite dimension, a weak derivative `U` of `u` on `Ω` is locally integrable on `Ω` as an
operator-valued function: it is a finite sum of its values on a basis, each locally integrable by
definition. -/
theorem HasWeakFDerivOn.locallyIntegrableOn_deriv [FiniteDimensional ℝ E] {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) : LocallyIntegrableOn U Ω μ := by
  let b := Module.finBasis ℝ E
  -- The `i`-th term `x ↦ (b.coord i).smulRight (U x (b i))` of the expansion of `U` in `b`.
  let g : Fin (Module.finrank ℝ E) → E → E →L[ℝ] F := fun i x =>
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (LinearMap.toContinuousLinearMap (b.coord i))
      (U x (b i))
  have hU : U = fun x => ∑ i, g i x := by
    funext x
    ext v
    calc U x v = U x (∑ i, b.repr v i • b i) := by rw [b.sum_repr]
      _ = _ := by rw [map_sum]; simp [g]
  have hg : ∀ i, LocallyIntegrableOn (g i) Ω μ := fun i =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F _).locallyIntegrableOn_comp
      (h.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv
  have hsum : LocallyIntegrableOn (fun x => ∑ i, g i x) Ω μ :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ => hg i
  rwa [hU]

/-- The zero function has weak derivative `0` in every direction, for every `μ`: no translation
invariance is needed, since both sides of the defining identity vanish. Completeness of `F` is
assumed because it is part of `TauCeti.HasWeakLineDerivOn`. This is the zero of the vector space
structure that `TauCeti.HasWeakLineDerivOn.add`, `.neg` and `.const_smul` supply. -/
@[simp]
theorem hasWeakLineDerivOn_zero [CompleteSpace F] :
    HasWeakLineDerivOn μ Ω (0 : E → F) (0 : E → F) v :=
  ⟨‹CompleteSpace F›, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun _ => by simp⟩

/-- The zero function has weak Fréchet derivative `0`, for every `μ`. -/
@[simp]
theorem hasWeakFDerivOn_zero [CompleteSpace F] : HasWeakFDerivOn μ Ω (0 : E → F) 0 :=
  fun _ => hasWeakLineDerivOn_zero

/-- Weak differentiation commutes with negation. -/
theorem HasWeakLineDerivOn.neg (h : HasWeakLineDerivOn μ Ω u u' v) :
    HasWeakLineDerivOn μ Ω (-u) (-u') v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.neg, h.locallyIntegrableOn_deriv.neg, fun φ => ?_⟩
  simp only [Pi.neg_apply, smul_neg, integral_neg,
    h.integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_neg]

/-- Weak Fréchet differentiation commutes with negation. -/
theorem HasWeakFDerivOn.neg {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    HasWeakFDerivOn μ Ω (-u) (-U) := fun v => (h v).neg

end Defs

/-! ### Integrability of the defining integrands -/

section Integrability

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u u' : E → F}

/-- The direction-`v` derivative of a test function on `Ω` is again a test function on `Ω`, so it
too scales a function locally integrable on `Ω` to a globally integrable one. -/
theorem integrable_lineDeriv_smul_of_locallyIntegrableOn {w : E → F}
    (hw : LocallyIntegrableOn w Ω μ) (φ : 𝓓(Ω, ℝ)) (v : E) :
    Integrable (fun x => lineDeriv ℝ (φ : E → ℝ) x v • w x) μ := by
  simpa only [TestFunction.lineDerivCLM_apply_of_le le_top] using
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)).integrable_smul hw

omit [OpensMeasurableSpace E] in
/-- Replacing `u` by a function agreeing with it almost everywhere on `Ω` preserves the weak
derivative: only the restriction of `u` to `Ω` is seen. -/
theorem HasWeakLineDerivOn.congr_ae {w : E → F} (h : HasWeakLineDerivOn μ Ω u u' v)
    (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakLineDerivOn μ Ω w u' v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn.congr hw, h.locallyIntegrableOn_deriv,
    fun φ => ?_⟩
  rw [← h.integral_lineDeriv_smul_eq_neg_integral_smul φ]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [lineDeriv_of_notMem_tsupport (fun h' => hxΩ (φ.tsupport_subset h')) v]
    simp

omit [OpensMeasurableSpace E] in
/-- Replacing `u'` by a function agreeing with it almost everywhere on `Ω` preserves the weak
derivative. -/
theorem HasWeakLineDerivOn.congr_ae_deriv {w : E → F} (h : HasWeakLineDerivOn μ Ω u u' v)
    (hw : u' =ᵐ[μ.restrict Ω] w) : HasWeakLineDerivOn μ Ω u w v := by
  refine ⟨h.completeSpace, h.locallyIntegrableOn, h.locallyIntegrableOn_deriv.congr hw,
    fun φ => ?_⟩
  rw [h.integral_lineDeriv_smul_eq_neg_integral_smul φ]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxΩ : x ∈ (Ω : Set E)
  · rw [hx hxΩ]
  · rw [image_eq_zero_of_notMem_tsupport (fun h' => hxΩ (φ.tsupport_subset h'))]
    simp

omit [OpensMeasurableSpace E] in
/-- Replacing `u` by a function agreeing with it almost everywhere on `Ω` preserves the weak
Fréchet derivative. -/
theorem HasWeakFDerivOn.congr_ae {U : E → E →L[ℝ] F} {w : E → F} (h : HasWeakFDerivOn μ Ω u U)
    (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakFDerivOn μ Ω w U := fun v => (h v).congr_ae hw

omit [OpensMeasurableSpace E] in
/-- Replacing `U` by a map agreeing with it almost everywhere on `Ω` preserves the weak Fréchet
derivative. -/
theorem HasWeakFDerivOn.congr_ae_deriv {U W : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (hW : U =ᵐ[μ.restrict Ω] W) : HasWeakFDerivOn μ Ω u W := fun v =>
  (h v).congr_ae_deriv (hW.mono fun _ hx => congrArg (· v) hx)

/-- Extending a function and its weak directional derivative by zero preserves the weak
derivative on the original domain `Ω`. -/
theorem HasWeakLineDerivOn.indicator (h : HasWeakLineDerivOn μ Ω u u' v) :
    HasWeakLineDerivOn μ Ω ((Ω : Set E).indicator u) ((Ω : Set E).indicator u') v :=
  have hΩ : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  (h.congr_ae (indicator_ae_eq_restrict hΩ).symm).congr_ae_deriv
    (indicator_ae_eq_restrict hΩ).symm

/-- Extending a function and its weak Fréchet derivative field by zero preserves the weak
derivative on the original domain `Ω`. -/
theorem HasWeakFDerivOn.indicator {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) :
    HasWeakFDerivOn μ Ω ((Ω : Set E).indicator u) ((Ω : Set E).indicator U) :=
  have hΩ : NullMeasurableSet (Ω : Set E) μ := Ω.isOpen.measurableSet.nullMeasurableSet
  (h.congr_ae (indicator_ae_eq_restrict hΩ).symm).congr_ae_deriv
    (indicator_ae_eq_restrict hΩ).symm

end Integrability

/-! ### Linearity -/

section Linearity

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}

/-- Weak differentiation is additive. -/
theorem HasWeakLineDerivOn.add {u₁ u₁' u₂ u₂' : E → F} (h₁ : HasWeakLineDerivOn μ Ω u₁ u₁' v)
    (h₂ : HasWeakLineDerivOn μ Ω u₂ u₂' v) :
    HasWeakLineDerivOn μ Ω (u₁ + u₂) (u₁' + u₂') v := by
  refine ⟨h₁.completeSpace, h₁.locallyIntegrableOn.add h₂.locallyIntegrableOn,
    h₁.locallyIntegrableOn_deriv.add h₂.locallyIntegrableOn_deriv, fun φ => ?_⟩
  have hleft : ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (u₁ + u₂) x ∂μ =
      (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u₁ x ∂μ) +
        ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u₂ x ∂μ := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add
      (integrable_lineDeriv_smul_of_locallyIntegrableOn h₁.locallyIntegrableOn φ v)
      (integrable_lineDeriv_smul_of_locallyIntegrableOn h₂.locallyIntegrableOn φ v)
  have hright : ∫ x, (φ : E → ℝ) x • (u₁' + u₂') x ∂μ =
      (∫ x, (φ : E → ℝ) x • u₁' x ∂μ) + ∫ x, (φ : E → ℝ) x • u₂' x ∂μ := by
    simp only [Pi.add_apply, smul_add]
    exact integral_add (φ.integrable_smul h₁.locallyIntegrableOn_deriv)
      (φ.integrable_smul h₂.locallyIntegrableOn_deriv)
  rw [hleft, hright, h₁.integral_lineDeriv_smul_eq_neg_integral_smul φ,
    h₂.integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_add]

/-- Weak differentiation is compatible with subtraction. -/
theorem HasWeakLineDerivOn.sub {u₁ u₁' u₂ u₂' : E → F} (h₁ : HasWeakLineDerivOn μ Ω u₁ u₁' v)
    (h₂ : HasWeakLineDerivOn μ Ω u₂ u₂' v) :
    HasWeakLineDerivOn μ Ω (u₁ - u₂) (u₁' - u₂') v := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Weak differentiation commutes with a continuous linear map on the codomain. -/
theorem HasWeakLineDerivOn.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (h : HasWeakLineDerivOn μ Ω u u' v) (L : F →L[ℝ] G) :
    HasWeakLineDerivOn μ Ω (fun x => L (u x)) (fun x => L (u' x)) v := by
  have := h.completeSpace
  refine ⟨‹CompleteSpace G›, L.locallyIntegrableOn_comp h.locallyIntegrableOn,
    L.locallyIntegrableOn_comp h.locallyIntegrableOn_deriv, fun φ => ?_⟩
  calc ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • L (u x) ∂μ
      = L (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • u x ∂μ) := by
        rw [← ContinuousLinearMap.integral_comp_comm L
          (integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn φ v)]
        simp
    _ = L (-∫ x, (φ : E → ℝ) x • u' x ∂μ) := by
        rw [h.integral_lineDeriv_smul_eq_neg_integral_smul φ]
    _ = -∫ x, (φ : E → ℝ) x • L (u' x) ∂μ := by
        rw [map_neg]
        congr 1
        rw [← ContinuousLinearMap.integral_comp_comm L
          (φ.integrable_smul h.locallyIntegrableOn_deriv)]
        simp

/-- Weak Fréchet differentiation is additive. -/
theorem HasWeakFDerivOn.add {u₁ u₂ : E → F} {U₁ U₂ : E → E →L[ℝ] F}
    (h₁ : HasWeakFDerivOn μ Ω u₁ U₁) (h₂ : HasWeakFDerivOn μ Ω u₂ U₂) :
    HasWeakFDerivOn μ Ω (u₁ + u₂) (U₁ + U₂) := fun v => (h₁ v).add (h₂ v)

/-- Weak Fréchet differentiation is compatible with subtraction. -/
theorem HasWeakFDerivOn.sub {u₁ u₂ : E → F} {U₁ U₂ : E → E →L[ℝ] F}
    (h₁ : HasWeakFDerivOn μ Ω u₁ U₁) (h₂ : HasWeakFDerivOn μ Ω u₂ U₂) :
    HasWeakFDerivOn μ Ω (u₁ - u₂) (U₁ - U₂) := fun v => (h₁ v).sub (h₂ v)

/-- Weak Fréchet differentiation commutes with a continuous linear map on the codomain. -/
theorem HasWeakFDerivOn.clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U) (L : F →L[ℝ] G) :
    HasWeakFDerivOn μ Ω (fun x => L (u x)) (fun x => L.comp (U x)) := fun v =>
  (h v).clm_comp L

end Linearity

/-! ### Testing against vector-valued test functions -/

section Inner

open scoped InnerProductSpace

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

end Inner

/-! ### Scaling the direction -/

section SmulDirection

variable [MeasurableSpace E] {μ : Measure E} {u u' : E → F}

end SmulDirection

/-! ### Assembling the directions of a basis -/

section Basis

variable [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {u : E → F}

end Basis

section Classical

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u u' : E → F}

end Classical

/-! ### `C¹` functions and test functions are weakly differentiable

A function of class `C¹` on `Ω`, and in particular a test function, has its classical derivative
as a weak one. On an inner product space the derivative is recorded through its Riesz
representative, the gradient, which is the form in which the Sobolev spaces consume it. -/

section TestFunction

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

open scoped Gradient InnerProductSpace

end TestFunction

/-! ### Uniqueness -/

section Uniqueness

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} {u : E → F}

end Uniqueness

/-! ### The weak derivative of a classically differentiable function -/

section Comparison

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {u u' : E → F}

end Comparison

end TauCeti
