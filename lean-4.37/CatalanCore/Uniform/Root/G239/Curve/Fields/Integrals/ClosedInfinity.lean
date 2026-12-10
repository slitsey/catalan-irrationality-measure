module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.FullInfinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Bornology CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem tendsto_closedUpper_of_openUpper {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hc : ∀ x : ℝ, R < ‖(x : ℂ)‖ → ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} (x : ℂ))
    (ht : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 a)) :
    Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}), ‖f z-a‖ < ε/2 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  rw [eventually_inf_principal] at he
  obtain ⟨S,hS,hbase⟩ := hasBasis_cobounded_norm.eventually_iff.mp he
  rw [eventually_inf_principal]
  apply hasBasis_cobounded_norm.eventually_iff.mpr
  refine ⟨max (max R S) 0+1,trivial,?_⟩
  intro z hz hzi
  change max (max R S) 0+1 ≤ ‖z‖ at hz
  have hzR : R < ‖z‖ := by linarith [le_max_left R S,le_max_left (max R S) 0]
  have hzS : S < ‖z‖ := by linarith [le_max_right R S,le_max_left (max R S) 0]
  rw [dist_eq_norm]
  by_cases hzp : 0 < z.im
  · have hb := hbase hzS.le hzp
    linarith
  have him : z.im=0 := le_antisymm (not_lt.mp hzp) hzi
  have hzeq : z=(z.re : ℂ) := by apply Complex.ext <;> simp [him]
  have hzR' : R < ‖(z.re : ℂ)‖ := by rw [← hzeq]; exact hzR
  have hzS' : S < ‖(z.re : ℂ)‖ := by rw [← hzeq]; exact hzS
  have hb := norm_bound_at_real_of_upper (hc z.re hzR') hzS'
    (fun w hw hwn => (hbase hwn.le hw).le)
  rw [hzeq]
  linarith

 theorem continuousWithinAt_log_upper_real {x : ℝ} (hx : x ≠ 0) :
    ContinuousWithinAt log {z : ℂ | 0 ≤ z.im} (x : ℂ) := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · exact continuousWithinAt_log_of_re_neg_of_im_zero (by simpa only [ofReal_re] using hn) (by simp)
  · exact (hasDerivAt_log (Or.inl (by simpa only [ofReal_re] using hp))).continuousAt.continuousWithinAt

 theorem SheetFields.continuous_primitive_infty {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {g : ℂ → ℂ} (k : Fin 4) (hc : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hd : ∀ z : ℂ, 0 < z.im → HasDerivAt g (correctedSheet P y k z) z) :
    ∃ L : ℂ, Tendsto (fun z => g z-(![1,0,0,-1] : Fin 4 → ℂ) k*log z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 L) := by
  obtain ⟨L,hL⟩ := hy.corrected_primitive_infty h k hd
  refine ⟨L,tendsto_closedUpper_of_openUpper (R := 1) ?_ hL⟩
  intro x hx
  have hx0 : x ≠ 0 := by intro he; subst x; norm_num at hx
  exact (hc (x : ℂ) (by simp)).sub
    (continuousWithinAt_const.mul (continuousWithinAt_log_upper_real hx0))

#print axioms SheetFields.continuous_primitive_infty
end CatalanCore.Uniform.Root.G239.Curve
