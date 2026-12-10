module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ClusterSimple
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.Spectator
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.RealLimitOfFullFiber
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem tendsto_cobounded_of_no_mapClusterPt {α : Type*} {l : Filter α} {f : α → ℂ}
    (hc : ∀ c, ¬MapClusterPt c l f) : Tendsto f l (cobounded ℂ) := by
  apply (Filter.hasBasis_cobounded_norm (E := ℂ)).tendsto_right_iff.mpr
  intro R hR
  by_contra hn
  have hf : ∃ᶠ z in l, f z ∈ closedBall (0 : ℂ) R :=
    (Filter.not_eventually.mp hn).mono (fun z hz => mem_closedBall_zero_iff.mpr (le_of_lt (lt_of_not_ge hz)))
  obtain ⟨c,hcK,hcp⟩ := (isCompact_closedBall (0 : ℂ) R).exists_mapClusterPt_of_frequently hf
  exact hc c hcp

theorem upper_root_escapes_of_boundary_nonreal {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {a : ℝ} {J : Set ℝ} (ha : a ∈ closure J)
    (r : ℂ → ℂ) (hra : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0)
    (hs : ∀ c : ℂ, d.G c a=0 → d.Gy c a ≠ 0)
    (hreal : ∀ c : ℂ, d.G c a=0 → c.im=0)
    (hn : ∀ x ∈ J, (boundaryValue r x).im ≠ 0) :
    Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (a : ℂ)) (cobounded ℂ) := by
  apply tendsto_cobounded_of_no_mapClusterPt
  intro c hc
  have hroot : d.G c a=0 := by
    apply cluster_zero_of_continuous_equation (quartic_analytic d ((a : ℂ),c)).continuousAt
      (tendsto_id.mono_left nhdsWithin_le_nhds) hc
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hrq z hz
  have ht := upper_simple_cluster_limit h r hra hrq hc (hs c hroot)
  have hb := simple_real_limit_boundary_real d ht hroot (hs c hroot) (hreal c hroot) hrq
  haveI : NeBot (𝓝[J] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
  obtain ⟨x,hx,hxr⟩ := ((show ∀ᶠ x in 𝓝[J] a, x ∈ J from self_mem_nhdsWithin).and
    (hb.filter_mono nhdsWithin_le_nhds)).exists
  exact hn x hx hxr

set_option maxHeartbeats 800000 in
theorem minus_one_nonreal_branch_escapes {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : ℂ → ℂ) (hra : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrq : ∀ z, 0 < z.im → d.G (r z) z=0)
    (hn : ∀ x ∈ e.interval 1, (boundaryValue r x).im ≠ 0) :
    Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (cobounded ℂ) ∧
    Tendsto (fun z : ℂ => (r z)⁻¹) (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (𝓝 0) := by
  have hs (c : ℂ) (hc : d.G c ((-1 : ℝ) : ℂ)=0) : d.Gy c ((-1 : ℝ) : ℂ) ≠ 0 := by
    have hcp : Polynomial.aeval c (d.GPolynomial (-1))=0 := by
      simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.G,Complex.ofReal_neg,Complex.ofReal_one] using hc
    simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.Gy,Complex.ofReal_neg,Complex.ofReal_one] using
      h.regular_minus_one.2.aeval_derivative_ne_zero hcp
  have ht := upper_root_escapes_of_boundary_nonreal h (a := (-1 : ℝ)) (J := e.interval 1)
    (by change (-1 : ℝ) ∈ closure (Set.Ioo e.uL (-1)); rw [closure_Ioo e.order.1.ne]; exact ⟨e.order.1.le,le_rfl⟩)
    r hra hrq hs
    (fun c hc => minus_one_physical_roots_real h (by simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hc)) hn
  have ht' : Tendsto r (𝓝[{z : ℂ | 0 < z.im}] (-1 : ℂ)) (cobounded ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using ht
  exact ⟨ht',by simpa only [Function.comp_def] using Filter.tendsto_inv₀_cobounded.comp ht'⟩

#print axioms upper_root_escapes_of_boundary_nonreal
#print axioms minus_one_nonreal_branch_escapes
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked