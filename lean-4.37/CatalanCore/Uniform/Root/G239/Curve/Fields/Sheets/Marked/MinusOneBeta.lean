module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.MinusOneSpectators
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.EscapePole
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.LimitOrder
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.OrderFromLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem minus_one_beta_limits_order {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (hleft : ∀ x ∈ e.interval 1, (boundaryValue (r 0) x).im < 0 ∧ 0 < (boundaryValue (r 2) x).im)
    (hbeta : ∀ x ∈ e.interval 1, (boundaryValue (r 3) x).re < (boundaryValue (r 1) x).re) :
    ∃ c3 c1 : ℝ, c3 < c1 ∧ d.G c3 (-1)=0 ∧ d.G c1 (-1)=0 ∧
      Tendsto (r 3) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (𝓝 (c3 : ℂ)) ∧
      Tendsto (r 1) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (𝓝 (c1 : ℂ)) := by
  have he0 := (minus_one_nonreal_branch_escapes h (r 0) (hra 0) (hrq 0)
    (fun x hx => ne_of_lt (hleft x hx).1)).1
  have he2 := (minus_one_nonreal_branch_escapes h (r 2) (hra 2) (hrq 2)
    (fun x hx => ne_of_gt (hleft x hx).2)).1
  have hfinite := minus_one_spectators_finite h r hra hrq hri he0 he2
  obtain ⟨c3,hc3,ht3⟩ := hfinite 3 (by decide) (by decide)
  obtain ⟨c1,hc1,ht1⟩ := hfinite 1 (by decide) (by decide)
  let a : ℝ := -1
  have ht3' : Tendsto (r 3) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (c3 : ℂ)) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using ht3
  have ht1' : Tendsto (r 1) (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (𝓝 (c1 : ℂ)) := by
    simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using ht1
  have hc3' : d.G c3 a=0 := by simpa only [a,Complex.ofReal_neg,Complex.ofReal_one] using hc3
  have hsimple : d.Gy c3 a ≠ 0 := by
    have hp : Polynomial.aeval (c3 : ℂ) (d.GPolynomial (-1))=0 := by
      simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.G] using hc3
    simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.Gy,a,Complex.ofReal_neg,Complex.ofReal_one] using
      h.regular_minus_one.2.aeval_derivative_ne_zero hp
  have hne : (c3 : ℂ) ≠ (c1 : ℂ) := upper_simple_limits_ne h r hrq hri 3 1 (by decide) ht3' ht1' hc3' hsimple
  have hle : c3 ≤ c1 := by
    have hh := boundary_order_limits_le h 1 (J := e.interval 1) (Subset.refl _)
      (by intro x hx he; change e.uL < x ∧ x < -1 at hx; rw [he] at hx; linarith [hx.2])
      (a := a) (by change (-1 : ℝ) ∈ closure (Set.Ioo e.uL (-1)); rw [closure_Ioo e.order.1.ne]; exact ⟨e.order.1.le,le_rfl⟩)
      (r 3) (r 1) (hra 3) (hra 1) (hrq 3) (hrq 1) ht3' ht1' (fun x hx => (hbeta x hx).le)
    simpa only [Complex.ofReal_re] using hh
  exact ⟨c3,c1,lt_of_le_of_ne hle (fun he => hne (congrArg Complex.ofReal he)),hc3,hc1,ht3,ht1⟩

#print axioms minus_one_beta_limits_order
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked