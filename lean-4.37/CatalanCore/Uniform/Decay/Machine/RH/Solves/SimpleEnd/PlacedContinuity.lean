module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PlacedBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UniformGauges

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem compact_placed_core_uniform {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {S : Set α} {K : Set β}
    {U V : α × β → Mat2} {Q : β → Mat2} {R : ℝ}
    (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (hS : IsCompact S) (hK : IsCompact K)
    (hU : ContinuousOn U (S ×ˢ K)) (hV : ContinuousOn V (S ×ˢ K))
    (hUu : ∀ p ∈ S, ∀ z ∈ K, IsUnit (U (p,z)))
    (hVu : ∀ p ∈ S, ∀ z ∈ K, IsUnit (V (p,z)))
    (hQu : ∀ z ∈ K, IsUnit (Q z)) (hR : 0 ≤ R)
    (hQ : ∀ z ∈ K, ‖Q z‖ ≤ R) (hQi : ∀ z ∈ K, ‖(Q z)⁻¹‖ ≤ R)
    {p : α} (hp : p ∈ S) :
    TendstoUniformlyOn (fun q z => place e (Q z*U (q,z)) (V (q,z)))
      (fun z => place e (Q z*U (p,z)) (V (p,z))) (𝓝[S] p) K ∧
    TendstoUniformlyOn (fun q z => (place e (Q z*U (q,z)) (V (q,z)))⁻¹)
      (fun z => (place e (Q z*U (p,z)) (V (p,z)))⁻¹) (𝓝[S] p) K := by
  have hpu := compact_parameter_uniform hS hK hU hp
  have hpv := compact_parameter_uniform hS hK hV hp
  constructor
  · exact uniform_place e (uniform_left_gauge hpu hR hQ) hpv
  · have hui := compact_matrix_inverse_uniform hS hK hU hUu hp
    have hvi := compact_matrix_inverse_uniform hS hK hV hVu hp
    have hi := uniform_place e (uniform_right_gauge hui hR hQi) hvi
    have he (q : α) (hq : q ∈ S) (z : β) (hz : z ∈ K) :
        place e ((U (q,z))⁻¹*(Q z)⁻¹) (V (q,z))⁻¹ =
          (place e (Q z*U (q,z)) (V (q,z)))⁻¹ := by
      rw [place_inverse e ((hQu z hz).mul (hUu q hq z hz)) (hVu q hq z hz),Matrix.mul_inv_rev]
    apply (hi.congr_right (fun z hz => he p hp z hz)).congr
    filter_upwards [self_mem_nhdsWithin] with q hq z hz
    exact he q hq z hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
