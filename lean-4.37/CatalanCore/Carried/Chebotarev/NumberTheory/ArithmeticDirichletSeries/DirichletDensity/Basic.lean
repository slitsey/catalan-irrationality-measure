/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.Algebra.Order.BigOperators.Sum.Slack
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.Convergence
public import CatalanCore.Carried.Chebotarev.NumberTheory.ArithmeticDirichletSeries.ZetaSumPartition
public import CatalanCore.Carried.Chebotarev.NumberTheory.NumberField.DirichletDensityBounds
import Mathlib.Algebra.BigOperators.Field

set_option autoImplicit true

public section

namespace NumberField.Set

open Filter IsDedekindDomain NumberField TauCeti
open scoped NumberField Topology

variable {K : Type*} [Field K] [NumberField K]
variable {S T U : Set (HeightOneSpectrum (𝓞 K))} {δ ε : ℝ}


/-- The set of all prime ideals has Dirichlet density one. -/
@[simp]
theorem hasDirichletDensity_univ :
    HasDirichletDensity (Set.univ : Set (HeightOneSpectrum (𝓞 K))) 1 := by
  refine hasDirichletDensity_iff.2 <| tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  exact (div_self (primeIdealZetaSum_univ_pos_of_one_lt hs).ne').symm






/-- **Lower Dirichlet-density bounds pass to supersets.** -/
theorem IsLowerDirichletDensityBound.mono_set (hST : S ⊆ T)
    (hS : IsLowerDirichletDensityBound S δ) : IsLowerDirichletDensityBound T δ := by
  refine isLowerDirichletDensityBound_iff.2 fun η hη ↦ ?_
  filter_upwards [isLowerDirichletDensityBound_iff.1 hS η hη,
    self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  exact hs.trans_le <| div_le_div_of_nonneg_right (primeIdealZetaSum_mono_set_of_one_lt hST hs1)
    (primeIdealZetaSum_nonneg _ s)

/-- **Upper Dirichlet-density bounds pass to subsets.** -/
theorem IsUpperDirichletDensityBound.mono_set (hST : S ⊆ T)
    (hT : IsUpperDirichletDensityBound T δ) : IsUpperDirichletDensityBound S δ := by
  refine isUpperDirichletDensityBound_iff.2 fun η hη ↦ ?_
  filter_upwards [isUpperDirichletDensityBound_iff.1 hT η hη,
    self_mem_nhdsWithin] with s hs (hs1 : 1 < s)
  exact (div_le_div_of_nonneg_right (primeIdealZetaSum_mono_set_of_one_lt hST hs1)
    (primeIdealZetaSum_nonneg _ s)).trans_lt hs

/-- **Squeeze.** A set of primes lying between two sets of Dirichlet density `δ` has Dirichlet
density `δ`. -/
theorem hasDirichletDensity_of_subset_of_subset (hST : S ⊆ T) (hTU : T ⊆ U)
    (hS : HasDirichletDensity S δ) (hU : HasDirichletDensity U δ) :
    HasDirichletDensity T δ :=
  hasDirichletDensity_of_upperBound_of_lowerBound
    (hU.isUpperDirichletDensityBound.mono_set hTU)
    (hS.isLowerDirichletDensityBound.mono_set hST)





end NumberField.Set
