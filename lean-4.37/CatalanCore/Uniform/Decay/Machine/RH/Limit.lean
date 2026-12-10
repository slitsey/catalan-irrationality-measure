module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Proof

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

/-! # Piece 1: local solutions that fit together -/

namespace CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-! ## 1. Local solutions that fit together -/

/-- **Piece 1.** Let `T κ` be transition matrices, bounded and continuous in a parameter `κ` of a compact space, with only the zero
row solution that vanishes at infinity. Then every `T'` close enough to some `T κ` has only the zero row solution that vanishes at infinity, and its
matrix solutions with value `1` at infinity are bounded, with their inverses, on any smaller closed cover. -/
theorem limit {ι K : Type} [Finite ι] [TopologicalSpace K] [CompactSpace K] {m : ℕ} (c : Cover ι)
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i) (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i)) (hVt : V c.top ∈ cobounded ℂ)
    (T : K → Transition c m) (B : ℝ) (hB : ∀ κ i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T κ).Q i j z‖ ≤ B)
    (hT : ∀ κ, ∀ ε > 0, ∀ᶠ κ' in 𝓝 κ, ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T κ').Q i j z - (T κ).Q i j z‖ ≤ ε)
    (h0 : ∀ κ h, (T κ).IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0) :
    ∃ η > 0, ∃ C : ℝ, ∀ κ, ∀ T' : Transition c m, (∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T'.Q i j z - (T κ).Q i j z‖ ≤ η) →
      (∀ h, T'.IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0) ∧
      ∀ H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ, (∀ r, T'.IsRow (Pi.single r 1) fun i z => H i z r) →
        ∀ i, ∀ z ∈ V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ C ∧ ‖(H i z)⁻¹‖ ≤ C := by
  exact LimitProof.limit_proof c V hV hVU hVc hVb hVt T B hB hT h0

end CatalanCore.Uniform.Decay.Machine.RH


