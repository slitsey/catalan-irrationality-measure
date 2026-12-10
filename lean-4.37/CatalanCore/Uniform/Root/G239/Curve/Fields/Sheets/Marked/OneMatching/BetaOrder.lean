module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.BetaOrder.InfinitySign
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.BetaOrder.InnerEndpoint
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.InfinityDifference
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_right_beta_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (hbeta : ∀ x < e.uL, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    ∀ x ∈ e.interval 6, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re := by
  obtain ⟨F,G,hF,hG,hF0,hG0,hd,he⟩ := infinity_beta_pair_germs h r hra hrq hri hinfty
  have ht := infinity_difference_scaled_limit hF hG (hF0.trans hG0.symm)
    (he.mono (fun u hu him => (hu him).1)) (he.mono (fun u hu him => (hu him).2))
  have h8 := oneMatching_beta_order_right_of_scaled_limit h r hra hrq hri hbeta (sub_ne_zero.mpr hd) ht
  have h7 := oneMatching_beta_order_through_m2 h r hra hrq hri hinfty h8
  exact oneMatching_beta_order_through_m1 h r hra hrq hri hinfty h7

#print axioms oneMatching_right_beta_order
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked