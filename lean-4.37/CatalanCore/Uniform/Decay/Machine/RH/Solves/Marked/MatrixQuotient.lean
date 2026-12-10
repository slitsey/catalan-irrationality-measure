module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.MatrixExtension

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Matrix
open scoped Matrix.Norms.Operator

theorem matrix_quotient_boundary_germ {F G J V W : ℂ → Mat} {x : ℂ}
    (hG : AnalyticAt ℂ G x) (hGu : IsUnit (G x)) (hW : AnalyticAt ℂ W x)
    (hFu : ∀ᶠ z in 𝓝 x, z.im ≠ 0 → IsUnit (F z))
    (hF : ∀ᶠ z in 𝓝 x, (0 < z.im → F z = G z) ∧ (z.im < 0 → F z * J z = G z))
    (hV : ∀ᶠ z in 𝓝 x, (0 < z.im → V z = W z) ∧ (z.im < 0 → V z * J z = W z)) :
    ∃ q : ℂ → Mat, AnalyticAt ℂ q x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → V z * (F z)⁻¹ = q z := by
  have hnear : ∀ᶠ z in 𝓝 x, IsUnit (G z) := hG.continuousAt.eventually (Units.isOpen.mem_nhds hGu)
  refine ⟨fun z => W z * (G z)⁻¹, hW.mul (analyticAt_matrix_inv hG hGu), ?_⟩
  filter_upwards [hnear, hFu, hF, hV] with z hGu hFu hF hV him
  rcases lt_or_gt_of_ne him with hn | hp
  · exact matrix_frame_cancel (hFu him) hGu (hF.2 hn) (hV.2 hn)
  · rw [hF.1 hp, hV.1 hp]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
