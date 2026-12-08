module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.PowerClock
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology Metric

/-- A clock with the same order as an analytic endpoint germ removes its
inverse singularity, even with a nonconstant analytic clock factor. -/
 theorem power_clock_chart_eventually {W H : ℂ → ℂ} {c : ℂ} {f : ℝ → ℂ} {n : ℕ}
    (hn : n ≠ 0) (hW : AnalyticAt ℂ W c) (hord : analyticOrderAt W c=n)
    (hH : AnalyticAt ℂ H 0) (hH0 : H 0 ≠ 0)
    (hf : ContinuousOn f (Ioo (0:ℝ) 1)) (hf0 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 c))
    (hlevel : ∀ᶠ σ : ℝ in 𝓝[>] 0, W (f σ)=(σ:ℂ)^n*H (σ:ℂ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0=c ∧ deriv g 0 ≠ 0 ∧
      f =ᶠ[𝓝[>] (0:ℝ)] (fun σ => g (σ:ℂ)) := by
  obtain ⟨φ,hφ,hφ0,hφd,hpow⟩ := analytic_power_coordinate hn hW hord
  obtain ⟨k,hk,hk0,hkn⟩ := analytic_root_factor hn hH hH0
  let r := hφ.hasStrictDerivAt.localInverse φ (deriv φ c) c hφd
  have hleft : ∀ᶠ z in 𝓝 c, r (φ z)=z := hφ.hasStrictDerivAt.eventually_left_inverse hφd
  have hkreal : ∀ᶠ σ : ℝ in 𝓝[>] 0, AnalyticAt ℂ k (σ:ℂ) ∧ k (σ:ℂ) ≠ 0 := by
    have ht : Tendsto (fun σ : ℝ => (σ:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    exact ht.eventually (hk.eventually_analyticAt.and (hk.continuousAt.eventually_ne hk0))
  have hgood := (hf0.eventually (hpow.and (hleft.and hφ.eventually_analyticAt))).and (hkreal.and hlevel)
  obtain ⟨U,hU,h0,hsub⟩ := mem_nhdsWithin.mp hgood
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp hU 0 h0
  let δ := min ε 1
  have hδ : 0<δ := lt_min hε (by norm_num)
  have good : ∀ σ ∈ Ioo (0:ℝ) δ,
      (W (f σ)=(φ (f σ))^n ∧ r (φ (f σ))=f σ ∧ AnalyticAt ℂ φ (f σ)) ∧
        (AnalyticAt ℂ k (σ:ℂ) ∧ k (σ:ℂ) ≠ 0) ∧ W (f σ)=(σ:ℂ)^n*H (σ:ℂ) := by
    intro σ hσ
    apply hsub
    refine ⟨hεsub ?_,hσ.1⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hσ.1]
    exact lt_of_lt_of_le hσ.2 (min_le_left _ _)
  have hsmall : Ioo (0:ℝ) δ ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have hcf := hf.mono hsmall
  let F : ℝ → ℂ := fun σ => φ (f σ)/((σ:ℂ)*k (σ:ℂ))
  have hF : ContinuousOn F (Ioo (0:ℝ) δ) := by
    have hc : ContinuousOn (fun σ => φ (f σ)) (Ioo (0:ℝ) δ) := fun σ hσ =>
      (good σ hσ).1.2.2.continuousAt.comp_continuousWithinAt (hcf σ hσ)
    have hkc : ContinuousOn (fun σ : ℝ => k (σ:ℂ)) (Ioo (0:ℝ) δ) := fun σ hσ =>
      ContinuousAt.comp_continuousWithinAt (f := fun σ : ℝ => (σ:ℂ))
        (good σ hσ).2.1.1.continuousAt Complex.continuous_ofReal.continuousWithinAt
    exact hc.div (Complex.continuous_ofReal.continuousOn.mul hkc)
      (fun σ hσ => mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ.1.ne') (good σ hσ).2.1.2)
  have hpower : ∀ σ ∈ Ioo (0:ℝ) δ, F σ^n=1 := by
    intro σ hσ
    dsimp only [F]
    rw [div_pow,←(good σ hσ).1.1,(good σ hσ).2.2,mul_pow,hkn]
    exact div_self (mul_ne_zero (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hσ.1.ne'))
      (by rw [←hkn]; exact pow_ne_zero n (good σ hσ).2.1.2))
  have hconst := root_constant hn isPreconnected_Ioo hF hpower
  let σ0 := δ/2
  have hσ0 : σ0 ∈ Ioo (0:ℝ) δ := by dsimp only [σ0]; constructor <;> linarith
  let d := F σ0
  have hdn : d^n=1 := hpower σ0 hσ0
  have hd : d ≠ 0 := by intro he; rw [he,zero_pow hn] at hdn; exact zero_ne_one hdn
  have hFd : ∀ σ ∈ Ioo (0:ℝ) δ, F σ=d := by
    intro σ hσ
    exact hconst ⟨σ,hσ,rfl⟩ ⟨σ0,hσ0,rfl⟩
  have hra : AnalyticAt ℂ r 0 := by simpa only [hφ0] using hφ.analyticAt_localInverse hφd
  have hrd : HasDerivAt r ((deriv φ c)⁻¹) 0 := by
    simpa only [hφ0] using (hφ.hasStrictDerivAt.to_localInverse hφd).hasDerivAt
  let m : ℂ → ℂ := fun z => d*z*k z
  have hm : AnalyticAt ℂ m 0 := (analyticAt_const.fun_mul analyticAt_id).fun_mul hk
  have hm0 : m 0=0 := by simp [m]
  have hmd : HasDerivAt m (d*k 0) 0 := by
    simpa only [m,id_eq,mul_one,mul_zero,zero_mul,add_zero] using
      (((hasDerivAt_id (0:ℂ)).const_mul d).fun_mul hk.differentiableAt.hasDerivAt)
  let g : ℂ → ℂ := fun z => r (m z)
  have hga : AnalyticAt ℂ g 0 := by
    simpa only [Function.comp_def] using AnalyticAt.comp (f := m)
      (show AnalyticAt ℂ r (m 0) by rw [hm0]; exact hra) hm
  have hgd : HasDerivAt g ((deriv φ c)⁻¹*(d*k 0)) 0 := by
    exact (show HasDerivAt r ((deriv φ c)⁻¹) (m 0) by rw [hm0]; exact hrd).comp 0 hmd
  have hval : g 0=c := by
    have hh := hleft.self_of_nhds
    rw [hφ0] at hh
    simpa only [g,hm0] using hh
  refine ⟨g,hga,hval,by rw [hgd.deriv]; exact mul_ne_zero (inv_ne_zero hφd) (mul_ne_zero hd hk0),?_⟩
  have hupper : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ<δ := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin,hupper] with σ hσ0 hσδ
  have hσ : σ ∈ Ioo (0:ℝ) δ := ⟨hσ0,hσδ⟩
  have he : φ (f σ)=d*((σ:ℂ)*k (σ:ℂ)) :=
    (div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hσ.1.ne') (good σ hσ).2.1.2)).mp (hFd σ hσ)
  calc
    f σ = r (φ (f σ)) := (good σ hσ).1.2.1.symm
    _ = g (σ:ℂ) := by rw [he]; dsimp [g,m]; congr 1; ring

#print axioms power_clock_chart_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
