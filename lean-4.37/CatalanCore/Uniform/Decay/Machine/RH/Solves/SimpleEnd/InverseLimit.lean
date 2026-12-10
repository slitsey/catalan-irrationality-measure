module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.InverseEstimate

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Filter Topology Set
open scoped Matrix.Norms.Operator

theorem moving_inverse_limit {ι α β : Type*} {l : Filter ι} {K : Set α}
    {F M : ι → β → α → Mat} {V : ι → β → Prop} {B : ℝ} (hB : 0 ≤ B)
    (hFu : ∀ᶠ j in l, ∀ p, V j p → ∀ z ∈ K, IsUnit (F j p z))
    (hMu : ∀ j p, V j p → ∀ z ∈ K, IsUnit (M j p z))
    (hMi : ∀ j p, V j p → ∀ z ∈ K, ‖(M j p z)⁻¹‖ ≤ B)
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ p, V j p → ∀ z ∈ K, ‖F j p z-M j p z‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ p, V j p → ∀ z ∈ K,
      ‖(F j p z)⁻¹-(M j p z)⁻¹‖ ≤ ε := by
  obtain ⟨δ,hδ,L,hL,hestimate⟩ := matrix_inverse_estimate hB
  intro ε hε
  let η := min (δ/2) (ε/(L+1))
  have hη : 0 < η := lt_min (half_pos hδ) (div_pos hε (by linarith))
  have hηδ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hηε : η ≤ ε/(L+1) := min_le_right _ _
  filter_upwards [hFu,hlim η hη] with j hjU hjLim p hp z hz
  have herror := hjLim p hp z hz
  have he := hestimate (F j p z) (M j p z) (hjU p hp z hz) (hMu j p hp z hz)
    (hMi j p hp z hz) (herror.trans_lt hηδ)
  calc
    ‖(F j p z)⁻¹-(M j p z)⁻¹‖ ≤ L*‖F j p z-M j p z‖ := he
    _ ≤ L*η := mul_le_mul_of_nonneg_left herror hL.le
    _ ≤ (L+1)*(ε/(L+1)) := mul_le_mul (by linarith) hηε hη.le (by linarith)
    _ = ε := by field_simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
