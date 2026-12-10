module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryUniqueness

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem real_ball_upper_point (x : ℝ) {w : ℂ} (hw : 0 < w.im) {R : ℝ} (hR : 0 < R) :
    ∃ z ∈ ball (x : ℂ) R, 0 < z.im ∧ z ≠ w := by
  let ε : ℝ := min (R/2) (w.im/2)
  have he : 0 < ε := lt_min (half_pos hR) (half_pos hw)
  have heR : ε < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hew : ε < w.im := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let z : ℂ := (x : ℂ)+(ε : ℂ)*I
  have hzi : z.im=ε := by simp [z,Complex.mul_im]
  refine ⟨z,?_,by rw [hzi]; exact he,?_⟩
  · rw [mem_ball,dist_eq_norm]
    have hh : z-(x : ℂ)=(ε : ℂ)*I := by dsimp [z]; ring
    rw [hh,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_of_nonneg he.le,mul_one]
    exact heR
  · intro hz
    have hh := congrArg Complex.im hz
    rw [hzi] at hh
    linarith

theorem exists_upper_boundary_germ {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0)
    (r : ℂ → ℂ) (hr : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrr : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z = F z := by
  obtain ⟨R,hR,f,hfa,hfr,hex⟩ := real_local_upper_enumeration h I hx hx0
  obtain ⟨z₀,hz₀,hz₀im,hz₀w⟩ := real_ball_upper_point x h.w_im hR
  have hconn : IsPreconnected (ball (x : ℂ) R ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_ball (x : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
  obtain ⟨i,hi⟩ := upper_branch_matches_local h isOpen_ball hconn r hr hrr f hfa hfr
    (fun z hz hzim y hy => (hex z hz hzim y).mp hy) hz₀ hz₀im hz₀w
  refine ⟨f i,hfa i x (mem_ball_self hR),?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR : (x : ℂ) ∈ ball (x : ℂ) R)] with z hz
  intro hzim
  exact hi ⟨hz,hzim⟩

#print axioms exists_upper_boundary_germ

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
