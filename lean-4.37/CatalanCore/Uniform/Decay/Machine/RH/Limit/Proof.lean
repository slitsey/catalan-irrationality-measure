module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Local

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- Compactness makes the local transition estimates uniform in the parameter. -/
theorem limit_proof {ι K : Type} [Finite ι] [TopologicalSpace K] [CompactSpace K] {m : ℕ} (c : Cover ι)
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i) (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i)) (hVt : V c.top ∈ cobounded ℂ)
    (T : K → Transition c m) (B : ℝ) (hB : ∀ κ i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T κ).Q i j z‖ ≤ B)
    (hT : ∀ κ, ∀ ε > 0, ∀ᶠ κ' in 𝓝 κ, ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T κ').Q i j z - (T κ).Q i j z‖ ≤ ε)
    (h0 : ∀ κ h, (T κ).IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0) :
    ∃ η > 0, ∃ C : ℝ, ∀ κ, ∀ T' : Transition c m, (∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T'.Q i j z - (T κ).Q i j z‖ ≤ η) →
      (∀ h, T'.IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0) ∧
      ∀ H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ, (∀ r, T'.IsRow (Pi.single r 1) fun i z => H i z r) →
        ∀ i, ∀ z ∈ V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ C ∧ ‖(H i z)⁻¹‖ ≤ C := by
  classical
  choose η hη C hlocal using fun κ => local_limit V hV hVU hVc hVb (T κ) B (hB κ) (h0 κ)
  let O : K → Set K := fun κ => interior
    {κ' | ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖(T κ').Q i j z - (T κ).Q i j z‖ ≤ η κ / 2}
  have hmem : ∀ κ, κ ∈ O κ := fun κ =>
    mem_interior_iff_mem_nhds.mpr (hT κ (η κ / 2) (half_pos (hη κ)))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O (fun _ => isOpen_interior)
    (fun κ _ => mem_iUnion.mpr ⟨κ, hmem κ⟩)
  obtain ⟨δ, hδ, hδη⟩ := finite_pos_lower s (fun κ => η κ / 2) (fun κ _ => half_pos (hη κ))
  let M : ℝ := ∑ κ ∈ s, max (C κ) 0
  refine ⟨δ, hδ, M, fun κ T' hT' => ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := mem_iUnion₂.mp (hs (mem_univ κ))
  have hnear := interior_subset hκ
  have hclose : ∀ i j, ∀ z ∈ c.U i ∩ c.U j,
      ‖T'.Q i j z - (T κ₀).Q i j z‖ ≤ η κ₀ := by
    intro i j z hz
    have htri := norm_sub_le_norm_sub_add_norm_sub (T'.Q i j z) ((T κ).Q i j z) ((T κ₀).Q i j z)
    have hfirst := hT' i j z hz
    have hsecond := hnear i j z hz
    have hδle := hδη κ₀ hκ₀
    linarith
  obtain ⟨huniq, hmatrix⟩ := hlocal κ₀ T' hclose
  refine ⟨huniq, fun H hH i z hz => ?_⟩
  obtain ⟨hu, hb, hi⟩ := hmatrix H hH i z hz
  have hCM : C κ₀ ≤ M := (le_max_left _ _).trans
    (Finset.single_le_sum (fun κ _ => le_max_right (C κ) 0) hκ₀)
  exact ⟨hu, hb.trans hCM, hi.trans hCM⟩

#print axioms limit_proof

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof
