module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.EndpointLimits
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.LoopLabels
open Filter Topology Set
open CatalanCore.Uniform.Decay.Machine.RH

theorem pair_left_limits {a c : ℝ} {f g A B : ℂ → ℂ}
    (hA : AnalyticAt ℂ A (c:ℂ)) (hB : AnalyticAt ℂ B (c:ℂ))
    (hform : ∀ᶠ z in 𝓝[≠] (c:ℂ), 0≤z.im →
      f z=A z+B z*(z-c)^(1/2:ℂ) ∧ g z=A z-B z*(z-c)^(1/2:ℂ)) :
    Tendsto (fun x : ℝ => f x) (𝓝[Ioo a c] c) (𝓝 (A c)) ∧
    Tendsto (fun x : ℝ => g x) (𝓝[Ioo a c] c) (𝓝 (A c)) := by
  have he : ∀ᶠ z : ℂ in 𝓝 (c:ℂ), z≠(c:ℂ) → 0≤z.im →
      f z=A z+B z*(z-c)^(1/2:ℂ) ∧ g z=A z-B z*(z-c)^(1/2:ℂ) := by
    simpa only [nhdsWithin,Filter.eventually_inf_principal,mem_compl_iff,mem_singleton_iff] using hform
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[Ioo a c] c) (𝓝 (c:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hroot := (EndsProof.shifted_sqrt_tendsto_zero (c:ℂ)).comp ht
  have hp := (hA.continuousAt.tendsto.comp ht).add ((hB.continuousAt.tendsto.comp ht).mul hroot)
  have hm := (hA.continuousAt.tendsto.comp ht).sub ((hB.continuousAt.tendsto.comp ht).mul hroot)
  simp only [mul_zero,add_zero,sub_zero] at hp hm
  constructor
  · apply hp.congr'
    filter_upwards [ht.eventually he,self_mem_nhdsWithin] with x hx hxi
    simpa only [Complex.sqrt,one_div,Function.comp_def] using (hx (by exact_mod_cast hxi.2.ne) (by simp)).1.symm
  · apply hm.congr'
    filter_upwards [ht.eventually he,self_mem_nhdsWithin] with x hx hxi
    simpa only [Complex.sqrt,one_div,Function.comp_def] using (hx (by exact_mod_cast hxi.2.ne) (by simp)).2.symm

theorem pole_zero_left_limit {a c : ℝ} {f H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H (c:ℂ))
    (hform : ∀ᶠ z in 𝓝[≠] (c:ℂ), 0≤z.im → f z=(0:ℂ)/(z-c)+H z) :
    Tendsto (fun x : ℝ => f x) (𝓝[Ioo a c] c) (𝓝 (H c)) := by
  have he : ∀ᶠ z : ℂ in 𝓝 (c:ℂ), z≠(c:ℂ) → 0≤z.im → f z=H z := by
    simpa only [nhdsWithin,Filter.eventually_inf_principal,mem_compl_iff,mem_singleton_iff,
      zero_div,zero_add] using hform
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[Ioo a c] c) (𝓝 (c:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply (hH.continuousAt.tendsto.comp ht).congr'
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with x hx hxi
  exact (hx (by exact_mod_cast hxi.2.ne) (by simp)).symm

theorem real_gap_transfer {a c : ℝ} (hac : a<c) {f g h : ℝ → ℂ} {A H : ℂ}
    (hf : Tendsto f (𝓝[Ioo a c] c) (𝓝 A))
    (hg : Tendsto g (𝓝[Ioo a c] c) (𝓝 A))
    (hh : Tendsto h (𝓝[Ioo a c] c) (𝓝 H))
    (hreal : ∀ x∈Ioo a c, (f x).im=0 ∧ (h x).im=0)
    (hgap : ∀ x∈Ioo a c, (h x).re<(f x).re) (hne : A≠H) :
    ∃ x∈Ioo a c, (h x).re<(g x).re := by
  haveI := right_nhdsWithin_Ioo_neBot hac
  have hAi : A.im=0 := tendsto_nhds_unique (Complex.continuous_im.tendsto A |>.comp hf)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hreal x hx).1.symm))
  have hHi : H.im=0 := tendsto_nhds_unique (Complex.continuous_im.tendsto H |>.comp hh)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hreal x hx).2.symm))
  have hle : H.re≤A.re := le_of_tendsto_of_tendsto
    (Complex.continuous_re.tendsto H |>.comp hh) (Complex.continuous_re.tendsto A |>.comp hf)
    (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hgap x hx).le)
  have hlt : H.re<A.re := lt_of_le_of_ne hle (by
    intro he
    apply hne
    exact Complex.ext he.symm (hAi.trans hHi.symm))
  have hpos := ((Complex.continuous_re.tendsto A |>.comp hg).sub
    (Complex.continuous_re.tendsto H |>.comp hh)).eventually
      (isOpen_Ioi.eventually_mem (sub_pos.mpr hlt))
  have hex : ∀ᶠ x in 𝓝[Ioo a c] c, x∈Ioo a c ∧ (h x).re<(g x).re := by
    filter_upwards [hpos,self_mem_nhdsWithin] with x hx hxi
    exact ⟨hxi,sub_pos.mp hx⟩
  exact hex.exists

#print axioms pair_left_limits
#print axioms pole_zero_left_limit
end CatalanCore.Uniform.Root.G239.Curve.LoopLabels
