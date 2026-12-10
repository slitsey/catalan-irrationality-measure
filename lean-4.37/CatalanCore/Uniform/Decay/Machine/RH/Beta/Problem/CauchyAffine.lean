module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Cauchy

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory

theorem cauchy_affine {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (a : ℂ)
    (hmatch : ∀ᵐ s : ℝ, f s = ((s : ℂ) - a) * g s) {z : ℂ} (hz : z.im ≠ 0) :
    cauchy f z = (z - a) * cauchy g z + ∫ s : ℝ, g s := by
  have heq : (fun s : ℝ => f s * ((s : ℂ) - z)⁻¹) =ᵐ[volume]
      (fun s : ℝ => (z - a) * (g s * ((s : ℂ) - z)⁻¹) + g s) := by
    filter_upwards [hmatch] with s hs
    rw [hs]
    have hn := real_sub_ne_zero hz s
    field_simp [hn]
    <;> ring
  unfold cauchy
  rw [integral_congr_ae heq, integral_add ((integrable_cauchy hg hz).const_mul _) hg,
    integral_const_mul]

#print axioms cauchy_affine

end CatalanCore.Uniform.Decay.Machine.RH.Beta
