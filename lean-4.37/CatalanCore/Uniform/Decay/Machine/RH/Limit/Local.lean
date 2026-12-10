module

public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Inverse

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitProof

/-- The full conclusion of the limit theorem near one fixed transition system. -/
theorem local_limit {ι : Type} [Finite ι] {c : Cover ι} {m : ℕ}
    (V : ι → Set ℂ) (hV : ∀ i, IsClosed (V i)) (hVU : ∀ i, V i ⊆ c.U i)
    (hVc : ∀ z, ∃ i, z ∈ interior (V i))
    (hVb : ∀ i, i ≠ c.top → IsBounded (V i))
    (S : Transition c m) (B : ℝ)
    (hB : ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖S.Q i j z‖ ≤ B)
    (h0 : ∀ g, S.IsRow 0 g → ∀ i, ∀ z ∈ c.U i, g i z = 0) :
    ∃ η > 0, ∃ C : ℝ, ∀ T : Transition c m,
      (∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T.Q i j z - S.Q i j z‖ ≤ η) →
      (∀ h, T.IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0) ∧
      ∀ H : ι → ℂ → Matrix (Fin m) (Fin m) ℂ,
        (∀ r, T.IsRow (Pi.single r 1) (fun i z => H i z r)) →
        ∀ i, ∀ z ∈ V i, IsUnit (H i z) ∧ ‖H i z‖ ≤ C ∧ ‖(H i z)⁻¹‖ ≤ C := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨η₀, hη₀, C₀, hC₀, hrow⟩ := local_row_bound V hV hVU hVc hVb S B hB h0
  choose η hη C hlocal using fun i => local_inverse_bound V hV hVU hVc hVb S B hB h0 i
  obtain ⟨δ, hδ, hδη⟩ := finite_pos_lower Finset.univ η (fun i _ => hη i)
  let M : ℝ := max ((m : ℝ) * C₀) (∑ i, max (C i) 0)
  refine ⟨min η₀ δ, lt_min hη₀ hδ, M, fun T hT => ?_⟩
  have htrow : ∀ i j, ∀ z ∈ c.U i ∩ c.U j, ‖T.Q i j z - S.Q i j z‖ ≤ η₀ :=
    fun i j z hz => (hT i j z hz).trans (min_le_left _ _)
  have huniq : ∀ h, T.IsRow 0 h → ∀ i, ∀ z ∈ c.U i, h i z = 0 :=
    fun h hh => zero_row_of_bound V hVU hVc (hrow T htrow) hh
  refine ⟨huniq, fun H hH i z hz => ⟨matrix_isUnit huniq hH i z (hVU i hz), ?_, ?_⟩⟩
  · apply (matrix_norm_le hC₀.le (fun r s => ?_)).trans (le_max_left _ _)
    have hr : ‖H i z r‖ ≤ C₀ := by
      simpa [Pi.norm_single] using hrow T htrow (Pi.single r 1) (fun i z => H i z r) (hH r) i z hz
    exact (norm_le_pi_norm (H i z r) s).trans hr
  · have ht : ∀ j k, ∀ w ∈ c.U j ∩ c.U k, ‖T.Q j k w - S.Q j k w‖ ≤ η i :=
      fun j k w hw => (hT j k w hw).trans
        ((min_le_right _ _).trans (hδη i (Finset.mem_univ i)))
    apply (hlocal i T ht H hH z hz).trans
    exact ((le_max_left (C i) 0).trans
      (Finset.single_le_sum (fun j _ => le_max_right (C j) 0) (Finset.mem_univ i))).trans
      (le_max_right _ _)

#print axioms local_limit

end CatalanCore.Uniform.Decay.Machine.RH.LimitProof

