module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LimitOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OrderFromLimits
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryOuterSwaps
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.EndpointMultiplicity
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ConjugateLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Polynomial Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_ordered_simple_limits {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ}
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) {a : ℝ} (ha : a ∈ closure J)
    (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    {c3 c1 : ℂ}
    (ht3 : Tendsto (r 3) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c3))
    (ht1 : Tendsto (r 1) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c1))
    (hc3 : d.G c3 a=0) (hs3 : d.Gy c3 a ≠ 0) (hr3 : c3.im=0) (hr1 : c1.im=0)
    (ho : ∀ x ∈ J, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) : c3.re < c1.re := by
  have hle := boundary_order_limits_le h I hJI hJ0 ha (r 3) (r 1) (hra 3) (hra 1) (hrq 3) (hrq 1) ht3 ht1 (fun x hx => (ho x hx).le)
  have hne := upper_simple_limits_ne h r hrq hri 3 1 (by decide) ht3 ht1 hc3 hs3
  exact lt_of_le_of_ne hle (fun he => hne (Complex.ext he (hr3.trans hr1.symm)))

theorem oneMatching_beta_order_through_m2 {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hinfty : ∀ k, Tendsto (fun z : ℂ => z*r k z) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im})
      (𝓝 ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ)))
    (ho : ∀ x ∈ e.interval 8, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    ∀ x ∈ e.interval 7, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re := by
  obtain ⟨L,hL,hs⟩ := boundary_outer_endpoint_limits_core h hra hrq hri hinfty 8 e.m₂ (Or.inr ⟨rfl,rfl⟩)
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have h80 : ∀ x ∈ e.interval 8, x ≠ 0 := by intro x hx; change e.m₂<x at hx; linarith
  have h70 : ∀ x ∈ e.interval 7, x ≠ 0 := by intro x hx; change e.m₁<x ∧ x<e.m₂ at hx; linarith [hx.1]
  have h7ca : ∀ x ∈ e.interval 7, x ≠ d.ca := by
    intro x hx he; change e.m₁<x ∧ x<e.m₂ at hx; rw [he] at hx; linarith [hx.1,h.ca_between.2]
  have hlo : (L 3).re < (L 1).re := oneMatching_ordered_simple_limits h 8 (Subset.refl _) h80
    (by change e.m₂ ∈ closure (Ioi e.m₂); simp) r hra hrq hri (hL 3).2.2 (hL 1).2.2
    (hL 3).1 (hs 3 (Or.inr rfl)) (hL 3).2.1 (hL 1).2.1 ho
  exact boundary_order_from_simple_limits h 7 isPreconnected_Ioo (Subset.refl _) h70 h7ca
    (by change e.m₂ ∈ closure (Ioo e.m₁ e.m₂); rw [closure_Ioo ho7.ne]; exact ⟨ho7.le,le_rfl⟩)
    r hra hrq hri 3 1 (hL 3).2.2 (hL 1).2.2 (hL 3).1 (hL 1).1
    (hs 3 (Or.inr rfl)) (hs 1 (Or.inl rfl)) (hL 3).2.1 (hL 1).2.1 hlo

#print axioms oneMatching_beta_order_through_m2
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked