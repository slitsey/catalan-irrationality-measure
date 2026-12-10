module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.PathEnumeration
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Filter Topology Bornology CatalanMeasure.Parametric

structure MarkedEnumeration {P : Parameters} (d : AlgebraicData P) (r : Fin 4 → ℂ → ℂ) : Prop where
  analytic : ∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0<z.im}
  quartic : ∀ k z, 0<z.im → d.G (r k z) z=0
  injective : ∀ z, 0<z.im → z≠d.w → Function.Injective (fun k => r k z)
  infinity : ∀ k, Tendsto (fun z : ℂ => z*r k z)
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0<z.im})
    (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ))
  zero : ∀ k, Tendsto (fun z : ℂ => z*r k z) (𝓝[{z : ℂ | 0<z.im}] (0:ℂ))
    (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k : ℂ))
  one : ∀ k, Tendsto (fun z : ℂ => (z-1)*r k z) (𝓝[{z : ℂ | 0<z.im}] (1:ℂ))
    (𝓝 ((![P.h0/P.n0,P.h0/P.n0,0,-AlgebraicData.b2 P] : Fin 4 → ℝ) k : ℂ))
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
