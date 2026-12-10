module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ParameterCompact
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Filter Topology Set Metric Matrix
open scoped Matrix.Norms.Operator

theorem continuousOn_matrix_inverse {α : Type*} [TopologicalSpace α] {m : ℕ}
    {S : Set α} {F : α → Matrix (Fin m) (Fin m) ℂ}
    (hF : ContinuousOn F S) (hu : ∀ x ∈ S, IsUnit (F x)) :
    ContinuousOn (fun x => (F x)⁻¹) S := by
  intro x hx
  obtain ⟨u,he⟩ := hu x hx
  have hi : ContinuousAt (Ring.inverse : Matrix (Fin m) (Fin m) ℂ → _) (F x) := by
    rw [← he]
    exact (analyticAt_inverse (𝕜 := ℂ) u).continuousAt
  simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using
    hi.comp_continuousWithinAt (hF x hx)

theorem compact_matrix_inverse_bounds {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {m : ℕ} {S : Set α} {K : Set β} {F : α × β → Matrix (Fin m) (Fin m) ℂ}
    (hS : IsCompact S) (hK : IsCompact K) (hF : ContinuousOn F (S ×ˢ K))
    (hu : ∀ p ∈ S, ∀ z ∈ K, IsUnit (F (p,z))) :
    ∃ B ≥ 0, ∀ p ∈ S, ∀ z ∈ K, ‖F (p,z)‖ ≤ B ∧ ‖(F (p,z))⁻¹‖ ≤ B := by
  obtain ⟨A,hA,ha⟩ := compact_parameter_norm_bound hS hK hF
  obtain ⟨C,hC,hc⟩ := compact_parameter_norm_bound hS hK
    (continuousOn_matrix_inverse hF (fun p hp => hu p.1 hp.1 p.2 hp.2))
  exact ⟨A+C,add_nonneg hA hC,fun p hp z hz =>
    ⟨(ha p hp z hz).trans (le_add_of_nonneg_right hC),
      (hc p hp z hz).trans (le_add_of_nonneg_left hA)⟩⟩

theorem compact_matrix_inverse_uniform {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {m : ℕ} {S : Set α} {K : Set β} {F : α × β → Matrix (Fin m) (Fin m) ℂ}
    (hS : IsCompact S) (hK : IsCompact K) (hF : ContinuousOn F (S ×ˢ K))
    (hu : ∀ p ∈ S, ∀ z ∈ K, IsUnit (F (p,z))) {p : α} (hp : p ∈ S) :
    TendstoUniformlyOn (fun q z => (F (q,z))⁻¹) (fun z => (F (p,z))⁻¹) (𝓝[S] p) K :=
  compact_parameter_uniform hS hK
    (continuousOn_matrix_inverse hF (fun q hq => hu q.1 hq.1 q.2 hq.2)) hp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

