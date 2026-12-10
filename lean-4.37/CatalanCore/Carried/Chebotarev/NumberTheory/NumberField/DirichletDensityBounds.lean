/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
import all Mathlib.NumberTheory.NumberField.DirichletDensity

set_option autoImplicit true

public section

open Filter IsDedekindDomain NumberField
open scoped Topology

namespace NumberField.Set

variable {K : Type*} [Field K] [NumberField K]

/-- Unfolds `HasDirichletDensity S δ` to the convergence, as `s → 1⁺`, of the ratio of the
partial prime sum over `S` to the sum over all primes. -/
theorem hasDirichletDensity_iff {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    S.HasDirichletDensity δ ↔
      Tendsto (fun s : ℝ ↦ S.primeIdealZetaSum s /
        NumberField.Set.primeIdealZetaSum (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s)
        (𝓝[>] 1) (𝓝 δ) :=
  Iff.rfl

/-- A real number `δ` is a lower Dirichlet-density bound for `S` if, for every positive `ε`,
the ratio defining Dirichlet density is eventually strictly above `δ - ε` as `s → 1⁺`. -/
def IsLowerDirichletDensityBound
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
    δ - ε < S.primeIdealZetaSum s /
      NumberField.Set.primeIdealZetaSum
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s

/-- A real number `δ` is an upper Dirichlet-density bound for `S` if, for every positive `ε`,
the ratio defining Dirichlet density is eventually strictly below `δ + ε` as `s → 1⁺`. -/
def IsUpperDirichletDensityBound
    (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
    S.primeIdealZetaSum s /
      NumberField.Set.primeIdealZetaSum
        (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s < δ + ε

/-- Characteristic restatement of a lower Dirichlet-density bound. -/
theorem isLowerDirichletDensityBound_iff
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    IsLowerDirichletDensityBound S δ ↔
      ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
        δ - ε < S.primeIdealZetaSum s /
          NumberField.Set.primeIdealZetaSum
            (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s :=
  Iff.rfl

/-- Characteristic restatement of an upper Dirichlet-density bound. -/
theorem isUpperDirichletDensityBound_iff
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} :
    IsUpperDirichletDensityBound S δ ↔
      ∀ ε, 0 < ε → ∀ᶠ s : ℝ in 𝓝[>] 1,
        S.primeIdealZetaSum s /
          NumberField.Set.primeIdealZetaSum
            (Set.univ : Set (HeightOneSpectrum (𝓞 K))) s < δ + ε :=
  Iff.rfl










/-- A Dirichlet density is a lower Dirichlet-density bound. -/
theorem HasDirichletDensity.isLowerDirichletDensityBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : S.HasDirichletDensity δ) :
    IsLowerDirichletDensityBound S δ := fun _ hε ↦
  (tendsto_order.1 (hasDirichletDensity_iff.1 h)).1 _ (sub_lt_self δ hε)

/-- A Dirichlet density is an upper Dirichlet-density bound. -/
theorem HasDirichletDensity.isUpperDirichletDensityBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ} (h : S.HasDirichletDensity δ) :
    IsUpperDirichletDensityBound S δ := fun _ hε ↦
  (tendsto_order.1 (hasDirichletDensity_iff.1 h)).2 _ (lt_add_of_pos_right δ hε)




/-- Matching lower and upper Dirichlet-density bounds force a Dirichlet density equal to their
common value. -/
theorem hasDirichletDensity_of_upperBound_of_lowerBound
    {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}
    (hupper : IsUpperDirichletDensityBound S δ)
    (hlower : IsLowerDirichletDensityBound S δ) :
    S.HasDirichletDensity δ :=
  hasDirichletDensity_iff.2 <| tendsto_order.2
    ⟨fun a ha ↦ (hlower _ (sub_pos.2 ha)).mono fun _ hs ↦ by linarith,
      fun b hb ↦ (hupper _ (sub_pos.2 hb)).mono fun _ hs ↦ by linarith⟩


end NumberField.Set
