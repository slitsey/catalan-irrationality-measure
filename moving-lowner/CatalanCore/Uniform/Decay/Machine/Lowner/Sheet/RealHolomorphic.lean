module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ReflectedArcs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open scoped ComplexConjugate

/-- On a real gap with zero density, the two actual reflected branches glue
holomorphically, including their defined real-axis values. -/
theorem reflectedField_real_germ_eq {P E : ℂ → ℂ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hE : AnalyticAt ℂ E (x : ℂ))
    (heq : E =ᶠ[𝓝[upper] (x : ℂ)] P)
    (hP : ∀ r ∈ Ioo a b, ContinuousWithinAt P upper (r : ℂ))
    (hIm : ∀ r ∈ Ioo a b, (P (r : ℂ)).im = Real.pi) :
    reflectedField P =ᶠ[𝓝 (x : ℂ)] (fun z => E z-(Real.pi : ℂ)*I) := by
  obtain ⟨U,hU,hxU,hEU,hagree⟩ := upper_germ_neighborhood hx hE heq hP
  let A : ℂ → ℂ := fun τ => (x : ℂ)-((1/2 : ℝ) : ℂ)+τ
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hAd (τ : ℂ) : HasDerivAt A 1 τ := by
    simpa [A] using (hasDerivAt_id τ).const_add ((x : ℂ)-((1/2 : ℝ) : ℂ))
  have hAhalf : A ((1/2 : ℝ) : ℂ) = (x : ℂ) := by dsimp [A]; ring
  have hAconj (τ : ℂ) : A (conj τ) = conj (A τ) := by simp [A,map_ofNat]
  let O := A ⁻¹' (U ∩ conj ⁻¹' U)
  have hO : IsOpen O := hA.isOpen_preimage _ (hU.inter (hU.preimage Complex.continuous_conj))
  have hhO : ((1/2 : ℝ) : ℂ) ∈ O := by change A _ ∈ U ∧ conj (A _) ∈ U; rw [hAhalf]; simpa using And.intro hxU hxU
  have hRe : ∀ᶠ τ in 𝓝 ((1/2 : ℝ) : ℂ), (A τ).re ∈ Ioo a b := by
    apply (Complex.continuous_re.comp hA).continuousAt.preimage_mem_nhds
    change Ioo a b ∈ 𝓝 (A ((1/2 : ℝ) : ℂ)).re
    rw [hAhalf,ofReal_re]
    exact isOpen_Ioo.mem_nhds hx
  have hOn : ∀ᶠ τ in 𝓝 ((1/2 : ℝ) : ℂ), τ ∈ O := hO.mem_nhds hhO
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hOn.and hRe)
  let V := ball ((1/2 : ℝ) : ℂ) r
  have hVU : A '' V ⊆ U := by rintro z ⟨τ,hτ,rfl⟩; exact (hball hτ).1.1
  have hVC : A '' V ⊆ conj ⁻¹' U := by rintro z ⟨τ,hτ,rfl⟩; exact (hball hτ).1.2
  have hAI : IsOpen (A '' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨τ,hτ,rfl⟩
    have hs : HasStrictDerivAt A 1 τ := by
      simpa [A] using (hasStrictDerivAt_id τ).const_add ((x : ℂ)-((1/2 : ℝ) : ℂ))
    rw [← hs.map_nhds_eq one_ne_zero]
    exact image_mem_map (isOpen_ball.mem_nhds hτ)
  have hEA : AnalyticOnNhd ℂ (fun τ => E (A τ)-conjugateFunction E (A τ)) V := by
    have hAhol : AnalyticOnNhd ℂ A V := fun τ _ => (analyticAt_const.add analyticAt_id)
    exact (((hEU.mono hVU).analyticOnNhd hAI).comp hAhol (by intro τ hτ; exact ⟨τ,hτ,rfl⟩)).sub
      ((((conjugateFunction_differentiableOn hU hEU).mono hVC).analyticOnNhd hAI).comp hAhol (by intro τ hτ; exact ⟨τ,hτ,rfl⟩))
  have hident := analytic_eq_on_real_interval isOpen_ball (convex_ball _ _).isPreconnected hEA
    (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => 2*(Real.pi : ℂ)*I) V)
    (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num) (mem_ball_self hr) (by
      intro s hs hsV
      have hzU := hVU ⟨(s : ℂ),hsV,rfl⟩
      have hzreal : ((A (s : ℂ)).re : ℂ) = A (s : ℂ) := by apply Complex.ext <;> simp [A]
      have him := hIm _ (hball hsV).2
      rw [hzreal] at him
      rw [hagree _ hzU (by simp [A,map_ofNat])] at him
      dsimp [conjugateFunction]
      have hcz : conj (A (s : ℂ)) = A (s : ℂ) := by simp [A,map_ofNat]
      simp only [Function.comp_def,hcz]
      apply Complex.ext <;> simp [mul_re,mul_im] <;> nlinarith)
  have hcenter : (x : ℂ) ∈ A '' V := ⟨((1/2 : ℝ) : ℂ),mem_ball_self hr,hAhalf⟩
  filter_upwards [hAI.mem_nhds hcenter] with z hz
  obtain ⟨τ,hτ,rfl⟩ := hz
  by_cases hi : 0 ≤ (A τ).im
  · rw [reflectedField_upper P hi,hagree _ (hVU ⟨τ,hτ,rfl⟩) hi]
  · rw [reflectedField_lower P (lt_of_not_ge hi)]
    have hpc : conjugateFunction P (A τ) = conjugateFunction E (A τ) := by
      dsimp [conjugateFunction]
      rw [hagree _ (hVC ⟨τ,hτ,rfl⟩) (by change 0 ≤ -(A τ).im; linarith)]
    rw [hpc]
    have hh : E (A τ)-conjugateFunction E (A τ)=2*(Real.pi : ℂ)*I := hident hτ
    linear_combination -hh

theorem reflectedField_differentiableAt_real {P E : ℂ → ℂ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hE : AnalyticAt ℂ E (x : ℂ))
    (heq : E =ᶠ[𝓝[upper] (x : ℂ)] P)
    (hP : ∀ r ∈ Ioo a b, ContinuousWithinAt P upper (r : ℂ))
    (hIm : ∀ r ∈ Ioo a b, (P (r : ℂ)).im = Real.pi) :
    DifferentiableAt ℂ (reflectedField P) (x : ℂ) := by
  exact (hE.differentiableAt.sub_const _).congr_of_eventuallyEq
    (reflectedField_real_germ_eq hx hE heq hP hIm)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedField_differentiableAt_real

#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedField_real_germ_eq
