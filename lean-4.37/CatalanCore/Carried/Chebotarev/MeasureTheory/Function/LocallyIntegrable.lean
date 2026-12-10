/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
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

set_option autoImplicit true

public section

open MeasureTheory Set TopologicalSpace

namespace MeasureTheory.LocallyIntegrableOn

variable {X F : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] [IsOrderedAddMonoid F]
  {μ : Measure X} {s : Set X} {f g : X → F}



end MeasureTheory.LocallyIntegrableOn

namespace MeasureTheory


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

/-- Extension by zero preserves local integrability on `t` when the function vanishes off a
closed set `K` and `t ∩ K` lies in its original domain `s`, which is null-measurable. The support
may meet the boundary of `t`; it need not be compact. -/
theorem indicator_of_isClosed (hf : LocallyIntegrableOn f s μ) (hs : NullMeasurableSet s μ)
    (ht : IsLocallyClosed t) (hK : IsClosed K) (hKs : t ∩ K ⊆ s)
    (hzero : ∀ᵐ x ∂μ.restrict s, x ∉ K → f x = 0) :
    LocallyIntegrableOn (s.indicator f) t μ := by
  apply (locallyIntegrableOn_iff ht).2
  intro C hCt hC
  have hCK : C ∩ K ⊆ s := fun x hx => hKs ⟨hCt hx.1, hx.2⟩
  have hi := (hf.integrableOn_compact_subset hCK (hC.inter_right hK)).integrable_indicator
    (hC.isClosed.measurableSet.inter hK.measurableSet)
  refine (hi.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem hC.isClosed.measurableSet,
    ((ae_restrict_iff'₀ hs).1 hzero).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hxC hx
  by_cases hxK : x ∈ K
  · simp [hxC, hxK, hCK ⟨hxC, hxK⟩]
  · by_cases hxs : x ∈ s
    · simp [hxC, hxK, hxs, hx hxs hxK]
    · simp [hxC, hxK, hxs]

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
