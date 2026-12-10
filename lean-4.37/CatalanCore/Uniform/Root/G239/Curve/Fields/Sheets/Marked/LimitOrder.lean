module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealGerms
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryRoots
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_limit_re {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ}
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0)
    (r : ℂ → ℂ) (hra : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0) {a : ℝ} {c : ℂ}
    (ht : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c)) :
    Tendsto (fun x : ℝ => (boundaryValue r x).re) (𝓝[J] a) (𝓝 c.re) := by
  have hl : Tendsto (fun z : ℂ => (1 : ℂ)*r z) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c) := by simpa only [one_mul] using ht
  have hb := boundary_profile_limit hl
    (fun x hx => exists_upper_boundary_germ h I (hJI hx) (hJ0 x hx) r hra hrq) (fun _ _ => continuousAt_const)
  simp only [one_mul] at hb
  exact Complex.continuous_re.continuousAt.tendsto.comp hb

theorem boundary_order_limits_le {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {J : Set ℝ}
    (hJI : J ⊆ e.interval I) (hJ0 : ∀ x ∈ J, x ≠ 0) {a : ℝ} (ha : a ∈ closure J)
    (r s : ℂ → ℂ) (hra : AnalyticOnNhd ℂ r {z | 0 < z.im}) (hsa : AnalyticOnNhd ℂ s {z | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0) (hsq : ∀ z, 0 < z.im → d.G (s z) z=0)
    {c c' : ℂ} (hr : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c))
    (hs : Tendsto s (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c'))
    (ho : ∀ x ∈ J, (boundaryValue r x).re ≤ (boundaryValue s x).re) : c.re ≤ c'.re := by
  haveI : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  apply le_of_tendsto_of_tendsto (boundary_limit_re h I hJI hJ0 r hra hrq hr) (boundary_limit_re h I hJI hJ0 s hsa hsq hs)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ho x hx

theorem upper_simple_limits_ne {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (i j : Fin 4) (hij : i ≠ j) {a : ℝ} {c c' : ℂ}
    (hi : Tendsto (r i) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c))
    (hj : Tendsto (r j) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 c'))
    (hc : d.G c a=0) (hs : d.Gy c a ≠ 0) : c ≠ c' := by
  letI := upper_real_nhds_neBot a
  intro he
  rw [← he] at hj
  have hR (k : Fin 4) : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), d.G (r k z) z=0 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hrq k z hz
  have heq := roots_eventually_equal d (tendsto_id.mono_left nhdsWithin_le_nhds) hi hj hc hs (hR i) (hR j)
  have hw : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), z ≠ d.w :=
    (eventually_ne_nhds (upper_ne_real h.w_im a).symm).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,⟨hz,hzi⟩,hzw⟩ := ((heq.and self_mem_nhdsWithin).and hw).exists
  exact hij (hri z hzi hzw hz)

#print axioms boundary_order_limits_le
#print axioms upper_simple_limits_ne
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked