module

public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

structure UpperFields (P : Parameters) (d : AlgebraicData P) (e : Ends)
    (y : Fin 4 → ℂ → ℂ) : Prop where
  quartic : ∀ k z, 0 < z.im → d.G (y k z) z = 0
  node : y 0 d.w = d.yw ∧ y 3 d.w = d.yw
  mark_infty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
    (cobounded ℂ ⊓ 𝓟 {z | 0<z.im})
    (𝓝 (( ![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ))
  mark_zero : ∀ k, Tendsto (fun z : ℂ => z*y k z) (𝓝[{z : ℂ | 0<z.im}] (0 : ℂ))
    (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k : ℂ))
  mark_one : ∀ k, Tendsto (fun z : ℂ => (z-1)*y k z) (𝓝[{z : ℂ | 0<z.im}] (1 : ℂ))
    (𝓝 ((![P.h0/P.n0,P.h0/P.n0,0,-AlgebraicData.b2 P] : Fin 4 → ℝ) k : ℂ))
  analytic : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im}
  injective : ∀ z : ℂ, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z)

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
