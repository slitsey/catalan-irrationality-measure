module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RankOne
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Separated

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Filter Topology

/-- The affine Cauchy relation for an arbitrary source map. -/
theorem cauchyAlong_affine {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ f g : X → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hg : Integrable g μ)
    (a : ℂ) (hmatch : ∀ᵐ u ∂μ, f u = (ψ u - a) * g u)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᵐ u ∂μ, δ ≤ ‖ψ u - z‖) :
    cauchyAlong μ ψ f z = (z - a) * cauchyAlong μ ψ g z + ∫ u, g u ∂μ := by
  have heq : (fun u => f u * (ψ u - z)⁻¹) =ᵐ[μ]
      (fun u => (z - a) * (g u * (ψ u - z)⁻¹) + g u) := by
    filter_upwards [hmatch, hsep] with u hu hs
    have hn : ψ u - z ≠ 0 := norm_pos_iff.mp (hδ.trans_le hs)
    rw [hu]
    field_simp [hn] <;> ring
  unfold cauchyAlong
  rw [integral_congr_ae heq,
    integral_add ((integrable_cauchyAlong hψ hg hδ hsep).const_mul _) hg,
    integral_const_mul]

/-- Multiplying the source mass by its reciprocal changes the pairing by rank one. -/
theorem cauchyAlong_reciprocal_source {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ f g : X → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hg : Integrable g μ)
    (hmatch : ∀ᵐ u ∂μ, f u = ψ u * g u)
    {z : ℂ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hsep : ∀ᵐ u ∂μ, δ ≤ ‖ψ u - z‖) (hsep0 : ∀ᵐ u ∂μ, ε ≤ ‖ψ u‖) :
    z * cauchyAlong μ ψ g z = cauchyAlong μ ψ f z - cauchyAlong μ ψ f 0 := by
  have hm : ∀ᵐ u ∂μ, f u = (ψ u - 0) * g u := by simpa only [sub_zero] using hmatch
  have hz := cauchyAlong_affine (z := z) hψ hg 0 hm hδ hsep
  have h0 := cauchyAlong_affine (z := (0 : ℂ)) hψ hg 0 hm hε (by simpa only [sub_zero] using hsep0)
  rw [hz, h0]
  simp only [sub_zero, zero_mul, zero_add, add_sub_cancel_right]
#print axioms cauchyAlong_reciprocal_source
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step

