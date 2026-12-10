module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.ExteriorReflection
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Complex Bornology
open scoped ComplexConjugate

 theorem tendsto_upperReflection_infty {f : ℂ → ℂ} {a R : ℝ}
    (hc : ∀ x : ℝ, R < ‖(x : ℂ)‖ → ContinuousWithinAt f {z : ℂ | 0 ≤ z.im} (x : ℂ))
    (ht : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (𝓝 (a : ℂ))) :
    Tendsto (upperReflection f) (cobounded ℂ) (𝓝 (a : ℂ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}), ‖f z-(a : ℂ)‖ < ε/2 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  rw [eventually_inf_principal] at he
  obtain ⟨S,hS,hbase⟩ := hasBasis_cobounded_norm.eventually_iff.mp he
  apply hasBasis_cobounded_norm.eventually_iff.mpr
  refine ⟨max (max R S) 0+1,trivial,?_⟩
  intro z hz
  change max (max R S) 0+1 ≤ ‖z‖ at hz
  have hzR : R < ‖z‖ := by linarith [le_max_left R S,le_max_left (max R S) 0]
  have hzS : S < ‖z‖ := by linarith [le_max_right R S,le_max_left (max R S) 0]
  rw [dist_eq_norm]
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · have hcn : S ≤ ‖conj z‖ := by simpa only [norm_conj] using hzS.le
    have hci : 0 < (conj z).im := by simp only [conj_im]; linarith
    have hb := hbase hcn hci
    have hEq : conj (f (conj z))-(a : ℂ)=conj (f (conj z)-(a : ℂ)) := by simp
    simp only [upperReflection,not_le.mpr hn,ite_false,hEq,norm_conj]
    linarith
  · have hzeq : z=(z.re : ℂ) := by apply Complex.ext <;> simp [he]
    have hzR' : R < ‖(z.re : ℂ)‖ := by rw [← hzeq]; exact hzR
    have hzS' : S < ‖(z.re : ℂ)‖ := by rw [← hzeq]; exact hzS
    have hb := norm_bound_at_real_of_upper (hc z.re hzR') hzS'
      (fun w hw hwn => (hbase hwn.le hw).le)
    have hEq : upperReflection f z=f (z.re : ℂ) := by simp [upperReflection,he,← hzeq]
    rw [hEq]
    linarith
  · simp only [upperReflection,hp.le,ite_true]
    have hb := hbase hzS.le hp
    linarith

#print axioms tendsto_upperReflection_infty
end CatalanCore.Uniform.Root.G239.Curve
