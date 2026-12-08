module
public import CatalanCore.Uniform.Decay.Machine.Lowner.CurveTransport
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set

/-- A holomorphic integrand on an open convex set has a primitive which is
locally Lipschitz up to every point of that set. -/
theorem convex_primitive {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, LocallyLipschitzOn U F ∧ ∀ z ∈ U, HasDerivAt F (f z) z := by
  obtain ⟨F, hF⟩ := hc.exists_forall_hasDerivWithinAt hf
  have hFa (z : ℂ) (hz : z ∈ U) : HasDerivAt F (f z) z :=
    (hF z hz).hasDerivAt (ho.mem_nhds hz)
  have hFd : DifferentiableOn ℂ F U := fun z hz => (hFa z hz).differentiableAt.differentiableWithinAt
  have hFc : ContDiffOn ℝ 1 F U := (hFd.contDiffOn ho).restrict_scalars ℝ
  exact ⟨F, hFc.locallyLipschitzOn hc, hFa⟩

theorem convex_path_transport {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {γ η : ℝ → ℂ} {a b c d : ℝ}
    (hγ : LocallyLipschitzOn (uIcc a b) γ) (hη : LocallyLipschitzOn (uIcc c d) η)
    (hγU : MapsTo γ (uIcc a b) U) (hηU : MapsTo η (uIcc c d) U)
    (hstart : γ a = η c) (hend : γ b = η d) :
    (∫ t in a..b, f (γ t) * deriv γ t) = ∫ t in c..d, f (η t) * deriv η t := by
  obtain ⟨F, hFl, hFd⟩ := convex_primitive ho hc hf
  rw [primitive_integral_path hγ (hFl.mono (image_subset_iff.mpr hγU)) (fun t ht => hFd _ (hγU ht)),
    primitive_integral_path hη (hFl.mono (image_subset_iff.mpr hηU)) (fun t ht => hFd _ (hηU ht)),
    hstart, hend]

end CatalanCore.Uniform.Decay.Machine.Lowner
