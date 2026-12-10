module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Chart
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Metric

 theorem primitive_limit_of_square_chart {g f Q : ℂ → ℂ} {e : ℝ}
    (hg : ∀ z : ℂ, 0 < z.im → HasDerivAt g (f z) z)
    (hQ : AnalyticAt ℂ Q 0)
    (he : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), 0 < w.re → 0 < w.im →
      2*w*f ((e : ℂ)+w^2)=Q w) :
    ∃ L : ℂ, Tendsto g (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 L) := by
  have hgood : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), DifferentiableAt ℂ Q w ∧
      (0 < w.re → 0 < w.im → 2*w*f ((e : ℂ)+w^2)=Q w) := by
    filter_upwards [hQ.eventually_analyticAt,he] with w hw hew
    exact ⟨hw.differentiableAt,hew⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hgood
  have hQD : DifferentiableOn ℂ Q (ball 0 r) := fun w hw => (hball hw).1.differentiableWithinAt
  obtain ⟨H,hHl,hHd⟩ := CatalanCore.Uniform.Decay.Machine.Lowner.convex_primitive
    isOpen_ball (convex_ball (0 : ℂ) r) hQD
  let P : ℂ → ℂ := fun w => (e : ℂ)+w^2
  let U : Set ℂ := ball 0 r ∩ ({w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < w.im})
  let V : ℂ → ℂ := fun w => g (P w)-H w
  have hUo : IsOpen U := isOpen_ball.inter
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im))
  have hUc : IsPreconnected U := ((convex_ball (0 : ℂ) r).inter
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))).isPreconnected
  have hVd (w : ℂ) (hw : w ∈ U) : HasDerivAt V 0 w := by
    have hPu : 0 < (P w).im := by
      dsimp [P]
      simp only [add_im,ofReal_im,pow_two,mul_im,zero_add]
      have hre : 0 < w.re := hw.2.1
      have him : 0 < w.im := hw.2.2
      nlinarith [mul_pos hre him]
    have hPd : HasDerivAt P (2*w) w := by
      convert ((hasDerivAt_id w).pow 2).const_add (e : ℂ) using 1 <;> simp [P,id_eq]
    have hd := ((hg (P w) hPu).comp w hPd).sub (hHd w hw.1)
    have hqw := (hball hw.1).2 hw.2.1 hw.2.2
    have hzero : f (P w)*(2*w)-Q w=0 := by dsimp [P]; rw [← hqw]; ring
    change HasDerivAt (fun u => g (P u)-H u) _ w at hd
    simpa only [hzero,V] using hd
  obtain ⟨K,hK⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun w hw => (hVd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hVd w hw).deriv)
  let S : ℂ → ℂ := fun z => (z-e)^(1/2 : ℂ)
  have harg : Tendsto (fun z : ℂ => z-e) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [sub_self,id_eq] using
      ((tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 (e : ℂ)) (𝓝 (e : ℂ))).mono_left
        nhdsWithin_le_nhds).sub_const (e : ℂ)
  have hcp : ContinuousAt (fun z : ℂ => z^(1/2 : ℂ)) (0 : ℂ) :=
    continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  have hSt : Tendsto S (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [S,Function.comp_def,zero_cpow (by norm_num : (1/2 : ℂ) ≠ 0)] using hcp.tendsto.comp harg
  have hHt : Tendsto (fun z => H (S z)+K) (𝓝[{z : ℂ | 0 < z.im}] (e : ℂ)) (𝓝 (H 0+K)) :=
    ((hHd 0 (by simpa using hr)).continuousAt.tendsto.comp hSt).add_const K
  refine ⟨H 0+K,hHt.congr' ?_⟩
  filter_upwards [hSt.eventually (Metric.ball_mem_nhds (0 : ℂ) hr),self_mem_nhdsWithin] with z hz hi
  have hSi : 0 < (z-(e : ℂ)).im := by simpa only [sub_im,ofReal_im,sub_zero] using hi
  have hSp := halfPower_upper hSi
  have hSw : S z ∈ U := ⟨hz,hSp⟩
  have hPz : P (S z)=z := by dsimp [P,S]; rw [halfPower_sq]; ring
  have hh := hK (S z) hSw
  change g (P (S z))-H (S z)=K at hh
  rw [hPz] at hh
  linear_combination -hh

#print axioms primitive_limit_of_square_chart
end CatalanCore.Uniform.Root.G239.Curve
