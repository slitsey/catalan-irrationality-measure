module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryReality
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryFour
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem oneMatching_beta_order_right_of_scaled_limit {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ k, AnalyticOnNhd ℂ (r k) {z | 0 < z.im})
    (hrq : ∀ k z, 0 < z.im → d.G (r k z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z))
    (hbeta : ∀ x < e.uL, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re)
    {L : ℂ} (hL : L ≠ 0)
    (ht : Tendsto (fun x : ℝ => (x : ℂ)^2*(boundaryValue (r 1) x-boundaryValue (r 3) x))
      (cobounded ℝ) (𝓝 L)) :
    ∀ x ∈ e.interval 8, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re := by
  rcases e.order with ⟨ho0,ho1,ho2,ho3,ho4,ho5,ho6,ho7⟩
  have h00 : ∀ x ∈ e.interval 0, x ≠ 0 := by intro x hx; change x<e.uL at hx; linarith
  have h0ca : ∀ x ∈ e.interval 0, x ≠ d.ca := fun x hx => four_root_interval_away_node h 0 hx (by decide)
  have hreal0 (x : ℝ) (hx : x<e.uL) (k : Fin 4) : (boundaryValue (r k) x).im=0 :=
    boundary_all_real_of_count_four_core h r hra hrq hri 0 hx (h00 x hx) (h0ca x hx) (by decide) k
  have hRe (x : ℝ) : ((x : ℂ)^2*(boundaryValue (r 1) x-boundaryValue (r 3) x)).re=
      x^2*((boundaryValue (r 1) x).re-(boundaryValue (r 3) x).re) := by
    simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,zero_mul,sub_zero]
  have htr : Tendsto (fun x : ℝ => x^2*((boundaryValue (r 1) x).re-(boundaryValue (r 3) x).re))
      (cobounded ℝ) (𝓝 L.re) := by
    simpa only [Function.comp_def,hRe] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have him : L.im=0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (ht.mono_left IsOrderBornology.atBot_le_cobounded))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot e.uL] with x hx
    simp only [Function.comp_def,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_im,hreal0 x hx 1,hreal0 x hx 3,sub_self,mul_zero,zero_mul,add_zero]
  have hnonneg : 0 ≤ L.re := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (htr.mono_left IsOrderBornology.atBot_le_cobounded)
    filter_upwards [eventually_lt_atBot e.uL] with x hx
    exact mul_nonneg (sq_nonneg x) (sub_pos.mpr (hbeta x hx)).le
  have hpos : 0 < L.re := lt_of_le_of_ne hnonneg (by
    intro he
    apply hL
    apply Complex.ext
    · exact he.symm
    · simpa using him)
  have he : ∀ᶠ x : ℝ in atTop, 0 < x^2*((boundaryValue (r 1) x).re-(boundaryValue (r 3) x).re) :=
    (htr.mono_left IsOrderBornology.atTop_le_cobounded).eventually_const_lt hpos
  obtain ⟨x,hx,hh⟩ := ((eventually_gt_atTop e.m₂).and he).exists
  have hxI : x ∈ e.interval 8 := hx
  have h80 : ∀ x ∈ e.interval 8, x ≠ 0 := by intro x hx; change e.m₂<x at hx; linarith
  have h8ca : ∀ x ∈ e.interval 8, x ≠ d.ca := fun x hx => four_root_interval_away_node h 8 hx (by decide)
  have hre := boundary_all_real_of_count_four_core h r hra hrq hri 8 hxI (h80 x hxI) (h8ca x hxI) (by decide)
  have horder : (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re :=
    sub_pos.mp (pos_of_mul_pos_right hh (sq_nonneg x))
  exact boundary_order_propagates h 8 isPreconnected_Ioi (Subset.refl _) h80 h8ca r hra hrq hri 3 1 hxI (hre 3) (hre 1) horder

#print axioms oneMatching_beta_order_right_of_scaled_limit
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked