module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.BasePhaseGerm

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- A holomorphic upper germ agrees also on its real boundary wherever the
actual boundary function is continuous from above. -/
theorem upper_germ_neighborhood {P E : ℂ → ℂ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hE : AnalyticAt ℂ E (x : ℂ)) (heq : E =ᶠ[𝓝[upper] (x : ℂ)] P)
    (hP : ∀ r ∈ Ioo a b, ContinuousWithinAt P upper (r : ℂ)) :
    ∃ U : Set ℂ, IsOpen U ∧ (x : ℂ) ∈ U ∧ DifferentiableOn ℂ E U ∧
      (∀ z ∈ U, 0 ≤ z.im → P z = E z) := by
  obtain ⟨V,hV,hxV,hsub⟩ := mem_nhdsWithin.mp heq
  have hVr : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ V := hV.mem_nhds hxV
  have hRe : ∀ᶠ z in 𝓝 (x : ℂ), z.re ∈ Ioo a b := by
    change Complex.re ⁻¹' Ioo a b ∈ 𝓝 (x : ℂ)
    exact Complex.continuous_re.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)
  obtain ⟨r,hr,hgood⟩ := Metric.mem_nhds_iff.mp (hVr.and (hE.eventually_analyticAt.and hRe))
  let U := ball (x : ℂ) r
  have hU : IsOpen U := isOpen_ball
  have hEP : ∀ z ∈ U, 0 < z.im → E z = P z := by
    intro z hz hi
    exact hsub ⟨(hgood hz).1,hi⟩
  refine ⟨U,hU,mem_ball_self hr,(fun z hz => (hgood hz).2.1.differentiableAt.differentiableWithinAt),?_⟩
  intro z hz hi
  rcases eq_or_lt_of_le hi with he | he
  · have hzreal : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [← he]
    have hxr : z.re ∈ Ioo a b := (hgood hz).2.2
    have hPu := hP z.re hxr
    haveI := LownerSheet.upper_nhds_real_neBot z.re
    have hEc : Tendsto E (𝓝[upper] ((z.re : ℝ) : ℂ)) (𝓝 (E z)) := by
      have hh : Tendsto E (𝓝[upper] z) (𝓝 (E z)) := (hgood hz).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa only [hzreal] using hh
    have hEq : E =ᶠ[𝓝[upper] ((z.re : ℝ) : ℂ)] P := by
      have hu : ∀ᶠ w in 𝓝[upper] ((z.re : ℝ) : ℂ), w ∈ U := by
        rw [hzreal]
        exact nhdsWithin_le_nhds (hU.mem_nhds hz)
      filter_upwards [hu,self_mem_nhdsWithin] with w hw hiw
      exact hEP w hw hiw
    have hPc : Tendsto P (𝓝[upper] ((z.re : ℝ) : ℂ)) (𝓝 (P z)) := by simpa only [hzreal] using hPu.tendsto
    exact (tendsto_nhds_unique (hEc.congr' hEq) hPc).symm
  · exact (hEP z hz he).symm

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upper_germ_neighborhood
