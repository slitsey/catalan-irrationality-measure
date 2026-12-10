module

public import Mathlib

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 1: local solutions that fit together -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-! ## 1. Local solutions that fit together -/

/-- A finite open cover of the plane. The set `U top` contains a neighbourhood of infinity. -/
structure Cover (ι : Type) where
  U : ι → Set ℂ
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ z, ∃ i, z ∈ U i
  top : ι
  top_mem : U top ∈ cobounded ℂ

/-- Transition matrices on the overlaps. -/
structure Transition {ι : Type} (c : Cover ι) (m : ℕ) where
  Q : ι → ι → ℂ → Matrix (Fin m) (Fin m) ℂ
  holo : ∀ i j, DifferentiableOn ℂ (Q i j) (c.U i ∩ c.U j)
  self : ∀ i, ∀ z ∈ c.U i, Q i i z = 1
  mul : ∀ i j k, ∀ z ∈ c.U i ∩ c.U j ∩ c.U k, Q i j z * Q j k z = Q i k z

/-- A row solution: holomorphic rows on the sets of the cover, related by the transition matrices, with value `a` at infinity. -/
structure Transition.IsRow {ι : Type} {c : Cover ι} {m : ℕ} (T : Transition c m) (a : Fin m → ℂ) (h : ι → ℂ → Fin m → ℂ) : Prop where
  holo : ∀ i, DifferentiableOn ℂ (h i) (c.U i)
  rel : ∀ i j, ∀ z ∈ c.U i ∩ c.U j, h i z ᵥ* T.Q i j z = h j z
  infty : Tendsto (h c.top) (cobounded ℂ) (𝓝 a)


end CatalanCore.Uniform.Decay.Machine.RH

