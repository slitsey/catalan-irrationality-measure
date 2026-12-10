module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Arc.CubicAnalytic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Complex Set Filter Topology Metric

/-- The cube-root clock removes the cubic inverse singularity of any
continuous level branch approaching the tip. -/
 theorem cubic_clock_chart {W : ℂ → ℂ} {c : ℂ} {f : ℝ → ℂ} {T : ℝ}
    (hT : 0<T) (hW : AnalyticAt ℂ W c) (hord : analyticOrderAt W c=3)
    (hf : ContinuousOn f (Ioo (0:ℝ) 1)) (hf0 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c))
    (hlevel : ∀ σ ∈ Ioo (0:ℝ) 1, W (f σ)=((T:ℂ)*I)*(σ:ℂ)^3) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0=c ∧ deriv g 0 ≠ 0 ∧
      f =ᶠ[𝓝[>] (0:ℝ)] (fun σ => g (σ:ℂ)) := by
  obtain ⟨φ,hφ,hφ0,hφd,hpow⟩ := cubic_analytic_coordinate hW hord
  let r := hφ.hasStrictDerivAt.localInverse φ (deriv φ c) c hφd
  have hleft : ∀ᶠ z in 𝓝 c, r (φ z)=z := hφ.hasStrictDerivAt.eventually_left_inverse hφd
  have hgood := hf0.eventually (hpow.and (hleft.and hφ.eventually_analyticAt))
  obtain ⟨U,hU,h0,hsub⟩ := mem_nhdsWithin.mp hgood
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp hU 0 h0
  let δ := min ε 1
  have hδ : 0<δ := lt_min hε (by norm_num)
  have good : ∀ σ ∈ Ioo (0:ℝ) δ,
      W (f σ)=(φ (f σ))^3 ∧ r (φ (f σ))=f σ ∧ AnalyticAt ℂ φ (f σ) := by
    intro σ hσ
    apply hsub
    refine ⟨hεsub ?_,hσ.1⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hσ.1]
    exact lt_of_lt_of_le hσ.2 (min_le_left _ _)
  have hsmall : Ioo (0:ℝ) δ ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have hcf := hf.mono hsmall
  let F : ℝ → ℂ := fun σ => φ (f σ)/(σ:ℂ)
  have hF : ContinuousOn F (Ioo (0:ℝ) δ) := by
    have hc : ContinuousOn (fun σ => φ (f σ)) (Ioo (0:ℝ) δ) := fun σ hσ =>
      (good σ hσ).2.2.continuousAt.comp_continuousWithinAt (hcf σ hσ)
    exact hc.div Complex.continuous_ofReal.continuousOn (fun σ hσ => Complex.ofReal_ne_zero.mpr hσ.1.ne')
  have hcube : ∀ σ ∈ Ioo (0:ℝ) δ, F σ^3=(T:ℂ)*I := by
    intro σ hσ
    dsimp only [F]
    rw [div_pow,←(good σ hσ).1,hlevel σ (hsmall hσ)]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hσ.1.ne'))
  have hconst := cube_root_constant isPreconnected_Ioo hF hcube
  let σ0 := δ/2
  have hσ0 : σ0 ∈ Ioo (0:ℝ) δ := by dsimp only [σ0]; constructor <;> linarith
  let d := F σ0
  have hd3 : d^3=(T:ℂ)*I := hcube σ0 hσ0
  have hd : d ≠ 0 := by
    intro he
    rw [he,zero_pow (by norm_num : (3:ℕ)≠0)] at hd3
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne') Complex.I_ne_zero) hd3.symm
  have hFd : ∀ σ ∈ Ioo (0:ℝ) δ, F σ=d := by
    intro σ hσ
    exact hconst ⟨σ,hσ,rfl⟩ ⟨σ0,hσ0,rfl⟩
  have hra : AnalyticAt ℂ r 0 := by simpa only [hφ0] using hφ.analyticAt_localInverse hφd
  have hrd : HasDerivAt r ((deriv φ c)⁻¹) 0 := by
    simpa only [hφ0] using (hφ.hasStrictDerivAt.to_localInverse hφd).hasDerivAt
  let g : ℂ → ℂ := fun z => r (d*z)
  have hga : AnalyticAt ℂ g 0 := by
    simpa only [Function.comp_def,mul_zero] using AnalyticAt.comp (f := fun z : ℂ => d*z)
      (show AnalyticAt ℂ r (d*0) by simpa only [mul_zero] using hra)
      (analyticAt_const.fun_mul analyticAt_id)
  have hgd : HasDerivAt g ((deriv φ c)⁻¹*d) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => d*z) d 0 := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℂ)).const_mul d
    have hh := (show HasDerivAt r ((deriv φ c)⁻¹) (d*0) by simpa only [mul_zero] using hrd).comp (0:ℂ) hlin
    simpa only [Function.comp_def,id_eq,mul_zero,mul_one] using hh
  have hval : g 0=c := by
    have hh := hleft.self_of_nhds
    rw [hφ0] at hh
    simpa only [g,mul_zero] using hh
  refine ⟨g,hga,hval,by rw [hgd.deriv]; exact mul_ne_zero (inv_ne_zero hφd) hd,?_⟩
  have hupper : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<δ := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin,hupper] with σ hσ0 hσδ
  have hσ : σ ∈ Ioo (0:ℝ) δ := ⟨hσ0,hσδ⟩
  have he : φ (f σ)=d*(σ:ℂ) := (div_eq_iff (Complex.ofReal_ne_zero.mpr hσ.1.ne')).mp (hFd σ hσ)
  calc
    f σ = r (φ (f σ)) := (good σ hσ).2.1.symm
    _ = g (σ:ℂ) := by rw [he]

#print axioms cubic_clock_chart
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

