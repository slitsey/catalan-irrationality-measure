module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.SlitCenters
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.GermUniqueness

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem global_branch_from_node_ball {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball d.w R)) (hroot : ∀ z ∈ ball d.w R, d.G (f z) z = 0) :
    ∃ r : ℂ → ℂ, AnalyticOnNhd ℂ r {z | 0 < z.im} ∧
      (∀ z, 0 < z.im → d.G (r z) z = 0) ∧ EqOn r f (ball d.w R) := by
  obtain ⟨a,b,hai,hbi,har,hbr,haw,hwb,haR,hbR⟩ := exists_slit_centers h.w_im hR
  let U := slitDomain d.w a
  let V := slitDomain d.w b
  have hU : IsOpen U := slitDomain_open _ _
  have hV : IsOpen V := slitDomain_open _ _
  have haU : a ∈ U := slitDomain_center _ _ hai (ne_of_lt haw)
  have hbV : b ∈ V := slitDomain_center _ _ hbi (ne_of_gt hwb)
  letI : SimplyConnectedSpace U := slitDomain_simplyConnected d.w a hai har (ne_of_lt haw)
  letI : SimplyConnectedSpace V := slitDomain_simplyConnected d.w b hbi hbr (ne_of_gt hwb)
  have hcU : IsPreconnected (U ∩ ball d.w R) :=
    slitDomain_ball_connected d.w a hai har (ne_of_lt haw) haR
  have hcV : IsPreconnected (V ∩ ball d.w R) :=
    slitDomain_ball_connected d.w b hbi hbr (ne_of_gt hwb) hbR
  obtain ⟨r,hra,hrr,hrf⟩ := exists_regular_branch_matches h hU isOpen_ball hcU
    (fun _ hz => slitDomain_regular hz) f hf hroot ⟨a,haU⟩ haR
  obtain ⟨s,hsa,hsr,hsf⟩ := exists_regular_branch_matches h hV isOpen_ball hcV
    (fun _ hz => slitDomain_regular hz) f hf hroot ⟨b,hbV⟩ hbR
  have hrs : EqOn r s (U ∩ V) := slit_branches_agree h.w_im haw hwb hR hra hsa hrf hsf
  obtain ⟨q,hqa,hqr,hqs⟩ := exists_analytic_glue hU hV hra hsa hrs
  have hqf : EqOn q f ((U ∪ V) ∩ ball d.w R) := by
    intro z hz
    rcases hz.1 with hzU|hzV
    · exact (hqr hzU).trans (hrf ⟨hzU,hz.2⟩)
    · exact (hqs hzV).trans (hsf ⟨hzV,hz.2⟩)
  obtain ⟨g,hga,hgq,hgf⟩ := exists_analytic_glue (hU.union hV) isOpen_ball hqa hf hqf
  have hu : U ∪ V = {z : ℂ | 0 < z.im ∧ z ≠ d.w} := slitDomain_union d.w a b haw hwb
  have hcover : {z : ℂ | 0 < z.im} ⊆ (U ∪ V) ∪ ball d.w R := by
    intro z hz
    by_cases he : z = d.w
    · subst z
      exact Or.inr (mem_ball_self hR)
    · exact Or.inl (hu.symm ▸ ⟨hz,he⟩)
  refine ⟨g,hga.mono hcover,?_,hgf⟩
  intro z hz
  rcases hcover hz with hzUV|hzB
  · rw [hgq hzUV]
    rcases hzUV with hzU|hzV
    · rw [hqr hzU]; exact hrr z hzU
    · rw [hqs hzV]; exact hsr z hzV
  · rw [hgf hzB]; exact hroot z hzB

theorem global_branch_from_node_germ {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f d.w)
    (hroot : ∀ᶠ z in 𝓝 d.w, d.G (f z) z = 0) :
    ∃ r : ℂ → ℂ, AnalyticOnNhd ℂ r {z | 0 < z.im} ∧
      (∀ z, 0 < z.im → d.G (r z) z = 0) ∧ r =ᶠ[𝓝 d.w] f := by
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually_analyticAt.and hroot)
  obtain ⟨r,hra,hrr,hrf⟩ := global_branch_from_node_ball h hR f
    (fun z hz => (hball z hz).1) (fun z hz => (hball z hz).2)
  refine ⟨r,hra,hrr,?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR : d.w ∈ ball d.w R)] with z hz
  exact hrf hz

#print axioms global_branch_from_node_ball
#print axioms global_branch_from_node_germ

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
