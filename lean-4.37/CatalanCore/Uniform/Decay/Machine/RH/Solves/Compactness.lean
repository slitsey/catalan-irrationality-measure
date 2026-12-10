module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix
open scoped Matrix.Norms.Operator

/-- Apply compactness to a uniformly approaching family, with arbitrary extra parameters. -/
theorem eventual_local_bounds {ι K A : Type} [Finite ι] [TopologicalSpace K] [CompactSpace K]
    {m : ℕ} (c : Cover ι) (V : ι → Set ℂ)
    (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i)) (hVt : V c.top ∈ cobounded ℂ)
    (T : K → Transition c m) (B : ℝ)
    (hB : ∀ κ i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T κ).Q i j z‖ ≤ B)
    (hT : ∀ κ, ∀ ε > 0, ∀ᶠ κ' in 𝓝 κ, ∀ i j, ∀ z ∈ c.U i ∩ c.U j,
      ‖(T κ').Q i j z - (T κ).Q i j z‖ ≤ ε)
    (h0 : ∀ κ h, (T κ).IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0)
    (valid : ℕ → A → Prop) (κ : ℕ → A → K) (Q : ℕ → A → Transition c m)
    (hQ : ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ a, valid n a → ∀ i j,
      ∀ z ∈ c.U i ∩ c.U j, ‖(Q n a).Q i j z - (T (κ n a)).Q i j z‖ ≤ η) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ a, valid n a →
      (∀ h, (Q n a).IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0) ∧
      ∀ H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ,
        (∀ r, (Q n a).IsRow (Pi.single r 1) fun i z => H i z r) →
        ∀ i, ∀ z ∈ V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ C ∧ ‖(H i z)⁻¹‖ ≤ C := by
  obtain ⟨η, hη, C, h⟩ := limit c V hV hVU hVc hVb hVt T B hB hT h0
  refine ⟨C, ?_⟩
  filter_upwards [hQ η hη] with n hn
  intro a ha
  exact h (κ n a) (Q n a) (hn a ha)

end CatalanCore.Uniform.Decay.Machine.RH
