module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.SpectatorInterval
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_order_from_simple_limits {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J)
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) (hJca : ∀ x ∈ J, x ≠ d.ca)
    {a : ℝ} (ha : a ∈ closure J) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (i j : Fin 4) {c d' : ℂ}
    (hi : Tendsto (r i) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c))
    (hj : Tendsto (r j) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 d'))
    (hci : d.G c a=0) (hcj : d.G d' a=0) (hsi : d.Gy c a ≠ 0) (hsj : d.Gy d' a ≠ 0)
    (hcri : c.im=0) (hcrj : d'.im=0) (ho : c.re < d'.re) :
    ∀ x ∈ J, (boundaryValue (r i) x).re < (boundaryValue (r j) x).re := by
  haveI : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  have hrealI := simple_real_limit_real_on_interval h I hJ hJI hJ0 hJca ha (hra i) (hrq i) hi hci hsi hcri
  have hrealJ := simple_real_limit_real_on_interval h I hJ hJI hJ0 hJca ha (hra j) (hrq j) hj hcj hsj hcrj
  have hlim (k : Fin 4) {v : ℂ}
      (ht : Tendsto (r k) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 v)) :
      Tendsto (fun x : ℝ => (boundaryValue (r k) x).re) (𝓝[J] a) (𝓝 v.re) := by
    have hl : Tendsto (fun z : ℂ => (1 : ℂ)*r k z) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 v) := by simpa only [one_mul] using ht
    have hb := boundary_profile_limit hl
      (fun x hx => exists_upper_boundary_germ h I (hJI hx) (hJ0 x hx) (r k) (hra k) (hrq k)) (fun _ _ => continuousAt_const)
    simp only [one_mul] at hb
    exact Complex.continuous_re.continuousAt.tendsto.comp hb
  have he : ∀ᶠ x : ℝ in 𝓝[J] a, (boundaryValue (r i) x).re < (boundaryValue (r j) x).re := by
    exact ((hlim i hi).prodMk_nhds (hlim j hj)).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds ho)
  obtain ⟨x,hx,horder⟩ := ((show ∀ᶠ x in 𝓝[J] a, x ∈ J from self_mem_nhdsWithin).and he).exists
  exact boundary_order_propagates h I hJ hJI hJ0 hJca r hra hrq hri i j hx (hrealI x hx) (hrealJ x hx) horder

#print axioms boundary_order_from_simple_limits
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked