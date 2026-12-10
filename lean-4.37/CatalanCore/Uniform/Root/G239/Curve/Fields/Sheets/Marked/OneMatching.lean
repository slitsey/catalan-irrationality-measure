module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.Proof
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OneMatching.BetaOrder
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

-- The ordered zero/infinity quartet has the prescribed residues at one.
theorem one_marks_of_zero_infinity {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z = 0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    («h∞» : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (h0 : ∀ k, Tendsto (fun z : ℂ => z*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (0 : ℂ))
      (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k : ℂ)))
    (hbeta : ∀ x < e.uL, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    ∀ k, Tendsto (fun z : ℂ => (z-1)*r k z)
      (𝓝[{z : ℂ | 0 < z.im}] (1 : ℂ))
      (𝓝 ((![P.h0/P.n0,P.h0/P.n0,0,-AlgebraicData.b2 P] : Fin 4 → ℝ) k : ℂ)) := by
  exact oneMatching_marks_of_right_order h r hra hrq hri «h∞» h0
    (oneMatching_right_beta_order h r hra hrq hri «h∞» hbeta)

#print axioms one_marks_of_zero_infinity
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
