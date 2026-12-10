module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Gluing
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.SlitGeometry

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric

theorem analytic_agree_of_common_germ {U V W S : Set ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hS : IsPreconnected S) (hSU : S ⊆ U) (hSV : S ⊆ V)
    {f g h : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    (hfh : EqOn f h (U ∩ W)) (hgh : EqOn g h (V ∩ W))
    {z : ℂ} (hz : z ∈ S) (hzW : z ∈ W) : EqOn f g S := by
  apply (hf.mono hSU).eqOn_of_preconnected_of_eventuallyEq (hg.mono hSV) hS hz
  filter_upwards [hU.mem_nhds (hSU hz), hV.mem_nhds (hSV hz), hW.mem_nhds hzW] with t htU htV htW
  exact (hfh ⟨htU,htW⟩).trans (hgh ⟨htV,htW⟩).symm

theorem ball_has_left_right {w : ℂ} (hw : 0 < w.im) {R : ℝ} (hR : 0 < R) :
    (∃ z ∈ ball w R, 0 < z.im ∧ z.re < w.re) ∧
      ∃ z ∈ ball w R, 0 < z.im ∧ w.re < z.re := by
  have ht : 0 < R/2 := half_pos hR
  constructor
  · refine ⟨w-((R/2 : ℝ) : ℂ),?_,?_,?_⟩
    · rw [mem_ball, dist_eq_norm]
      have he : w-((R/2 : ℝ) : ℂ)-w = -((R/2 : ℝ) : ℂ) := by ring
      rw [he,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.le]
      linarith
    · simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hw
    · simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
  · refine ⟨w+((R/2 : ℝ) : ℂ),?_,?_,?_⟩
    · rw [mem_ball, dist_eq_norm]
      have he : w+((R/2 : ℝ) : ℂ)-w = ((R/2 : ℝ) : ℂ) := by ring
      rw [he,Complex.norm_real,Real.norm_of_nonneg ht.le]
      linarith
    · simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hw
    · simp only [Complex.add_re, Complex.ofReal_re]
      linarith

#print axioms analytic_agree_of_common_germ
#print axioms ball_has_left_right

theorem slit_branches_agree {w a b : ℂ} (hw : 0 < w.im)
    (ha : a.im < w.im) (hb : w.im < b.im) {R : ℝ} (hR : 0 < R)
    {f g h : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (slitDomain w a))
    (hg : AnalyticOnNhd ℂ g (slitDomain w b))
    (hfh : EqOn f h (slitDomain w a ∩ ball w R))
    (hgh : EqOn g h (slitDomain w b ∩ ball w R)) :
    EqOn f g (slitDomain w a ∩ slitDomain w b) := by
  let L : Set ℂ := {z | 0 < z.im ∧ z.re < w.re}
  let T : Set ℂ := {z | 0 < z.im ∧ w.re < z.re}
  have hL (c : ℂ) : L ⊆ slitDomain w c := fun z hz => ⟨hz.1,Or.inl (ne_of_lt hz.2)⟩
  have hT (c : ℂ) : T ⊆ slitDomain w c := fun z hz => ⟨hz.1,Or.inl (ne_of_gt hz.2)⟩
  have hcL : IsPreconnected L :=
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_lt w.re)).isPreconnected
  have hcT : IsPreconnected T :=
    ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_gt w.re)).isPreconnected
  obtain ⟨⟨l,hlB,hli,hlr⟩,r,hrB,hri,hrr⟩ := ball_has_left_right hw hR
  have heL := analytic_agree_of_common_germ (slitDomain_open w a) (slitDomain_open w b)
    isOpen_ball hcL (hL a) (hL b) hf hg hfh hgh (z := l) ⟨hli,hlr⟩ hlB
  have heT := analytic_agree_of_common_germ (slitDomain_open w a) (slitDomain_open w b)
    isOpen_ball hcT (hT a) (hT b) hf hg hfh hgh (z := r) ⟨hri,hrr⟩ hrB
  intro z hz
  rw [slitDomain_inter w a b ha hb] at hz
  rcases lt_or_gt_of_ne hz.2 with hlo|hhi
  · exact heL ⟨hz.1,hlo⟩
  · exact heT ⟨hz.1,hhi⟩

#print axioms slit_branches_agree

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
