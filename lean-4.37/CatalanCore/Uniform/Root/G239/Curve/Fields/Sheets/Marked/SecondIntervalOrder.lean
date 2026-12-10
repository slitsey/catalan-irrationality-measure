module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MinusOneOutgoing
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MinusOneBeta
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem second_interval_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hconj : ∀ x ∈ e.interval 1, ∀ i,
      star (boundaryValue (r i) x)=boundaryValue (r (Equiv.swap 0 2 i)) x)
    (hleft : ∀ x ∈ e.interval 1, (boundaryValue (r 0) x).im < 0 ∧ 0 < (boundaryValue (r 2) x).im)
    (hbeta : ∀ x ∈ e.interval 1, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    ∀ x ∈ e.interval 2,
      (boundaryValue (r 2) x).re < (boundaryValue (r 3) x).re ∧
      (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re ∧
      (boundaryValue (r 1) x).re < (boundaryValue (r 0) x).re := by
  obtain ⟨c3,c1,hc,hc3,hc1,ht3,ht1⟩ := minus_one_beta_limits_order h r hra hrq hri hleft hbeta
  obtain ⟨htop,hbot⟩ := minus_one_outgoing_extremes h r hra hrq hri hconj hleft
  let a : ℝ := -1
  have h0 : ∀ x ∈ e.interval 2, x ≠ 0 := by
    intro x hx he; have ho := e.order.2.2.1; rw [he] at hx; linarith [hx.2]
  have hca : ∀ x ∈ e.interval 2, x ≠ d.ca := by
    intro x hx he; rcases e.order with ⟨_,_,hcb,hs,_,_,_,_⟩
    rw [he] at hx; linarith [hx.2,h.ca_between.1]
  have ha : a ∈ closure (e.interval 2) := by
    change (-1 : ℝ) ∈ closure (Set.Ioo (-1) e.cb)
    rw [closure_Ioo e.order.2.1.ne]; exact ⟨le_rfl,e.order.2.1.le⟩
  letI : NeBot (𝓝[e.interval 2] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  have ht3' : Tendsto (r 3) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (c3 : ℂ)) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using ht3
  have ht1' : Tendsto (r 1) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (c1 : ℂ)) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using ht1
  have hsimple (c : ℝ) (hc : d.G c (-1)=0) : d.Gy c a ≠ 0 := by
    have hp : Polynomial.aeval (c : ℂ) (d.GPolynomial (-1))=0 := by
      simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.G] using hc
    simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.Gy,a,Complex.ofReal_neg,Complex.ofReal_one] using
      h.regular_minus_one.2.aeval_derivative_ne_zero hp
  have hbeta' : ∀ x ∈ e.interval 2, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re := by
    apply boundary_order_from_simple_limits h 2 isPreconnected_Ioo (Subset.refl _) h0 hca ha r hra hrq hri 3 1 ht3' ht1'
    · simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hc3
    · simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hc1
    · exact hsimple c3 hc3
    · exact hsimple c1 hc1
    · simp
    · simp
    · exact hc
  have hl3 : Tendsto (fun x : ℝ => (boundaryValue (r 3) x).re) (𝓝[e.interval 2] a) (𝓝 c3) := by
    simpa only [Complex.ofReal_re] using boundary_limit_re h 2 (Subset.refl _) h0 (r 3) (hra 3) (hrq 3) ht3'
  have hl1 : Tendsto (fun x : ℝ => (boundaryValue (r 1) x).re) (𝓝[e.interval 2] a) (𝓝 c1) := by
    simpa only [Complex.ofReal_re] using boundary_limit_re h 2 (Subset.refl _) h0 (r 1) (hra 1) (hrq 1) ht1'
  have he : ∀ᶠ x : ℝ in 𝓝[e.interval 2] a,
      (boundaryValue (r 2) x).re < (boundaryValue (r 3) x).re ∧
      (boundaryValue (r 1) x).re < (boundaryValue (r 0) x).re := by
    filter_upwards [hbot.eventually (eventually_lt_atBot (c3-1)),hl3.eventually_const_lt (by linarith : c3-1<c3),
      htop.eventually (eventually_gt_atTop (c1+1)),hl1.eventually_lt_const (by linarith : c1<c1+1)] with x hx2 hx3 hx0 hx1
    exact ⟨lt_trans hx2 hx3,lt_trans hx1 hx0⟩
  obtain ⟨x,hx,h23,h10⟩ := ((show ∀ᶠ x in 𝓝[e.interval 2] a, x ∈ e.interval 2 from self_mem_nhdsWithin).and he).exists
  have hreal := boundary_all_real_of_count_four_core h r hra hrq hri 2 hx (h0 x hx) (hca x hx) (by decide)
  have h23' := boundary_order_propagates h 2 isPreconnected_Ioo (Subset.refl _) h0 hca r hra hrq hri 2 3 hx (hreal 2) (hreal 3) h23
  have h10' := boundary_order_propagates h 2 isPreconnected_Ioo (Subset.refl _) h0 hca r hra hrq hri 1 0 hx (hreal 1) (hreal 0) h10
  exact fun t ht => ⟨h23' t ht,hbeta' t ht,h10' t ht⟩

#print axioms second_interval_order
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked