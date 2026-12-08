module
public import CatalanCore.Uniform.Decay.Machine.Lowner.ConvexTransport
public import CatalanCore.Uniform.Decay.Polygon.Primitive
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Normed.Affine.AddTorsor
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set CatalanCore.Uniform.Decay.Polygon

theorem convex_path_eq_segI {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : LocallyLipschitzOn (uIcc a b) γ) (hγU : MapsTo γ (uIcc a b) U) :
    (∫ t in a..b, f (γ t) * deriv γ t) = segI f (γ a) (γ b) := by
  let η : ℝ → ℂ := AffineMap.lineMap (γ a) (γ b)
  have hη : LocallyLipschitzOn (uIcc (0 : ℝ) 1) η :=
    (lipschitzWith_lineMap (γ a) (γ b)).locallyLipschitz.locallyLipschitzOn
  have hηU : MapsTo η (uIcc (0 : ℝ) 1) U := by
    intro t ht
    have htab : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    exact hc.lineMap_mem (hγU (left_mem_uIcc)) (hγU (right_mem_uIcc)) htab
  have h := convex_path_transport ho hc hf hγ hη hγU hηU (by simp [η]) (by simp [η])
  rw [h, segI_eq]
  apply intervalIntegral.integral_congr
  intro t ht
  have hd : deriv η t = γ b - γ a := AffineMap.hasDerivAt_lineMap.deriv
  exact congrArg (fun w => f (η t) * w) hd

end CatalanCore.Uniform.Decay.Machine.Lowner

