module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealIdentity

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex Metric

structure RealGermBall (f : ℝ → ℂ) (c : ℝ) where
  E : ℂ → ℂ
  r : ℝ
  positive : 0<r
  analytic : AnalyticOnNhd ℂ E (ball (c : ℂ) r)
  trace : ∀ t∈Icc (0 : ℝ) 1, (t : ℂ)∈ball (c : ℂ) r → E (t : ℂ)=f t

 theorem exists_realGermBall {f : ℝ → ℂ} {c : ℝ} {E : ℂ → ℂ}
    (hE : AnalyticAt ℂ E (c : ℂ))
    (he : (fun t : ℝ => E (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] c] f) :
    Nonempty (RealGermBall f c) := by
  obtain ⟨V,hV,hcV,hsub⟩ := mem_nhdsWithin.mp he
  have hRe : ∀ᶠ z in 𝓝 (c : ℂ), z.re∈V :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds (hV.mem_nhds hcV)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hE.eventually_analyticAt.and hRe)
  refine ⟨⟨E,r,hr,(fun z hz => (hball hz).1),?_⟩⟩
  intro t ht htb
  exact hsub ⟨by simpa only [ofReal_re] using (hball htb).2,ht⟩

 theorem exists_interval_projection (z : ℂ) :
    ∃ p∈Icc (0 : ℝ) 1, ∀ u∈Icc (0 : ℝ) 1, ‖(p : ℂ)-(u : ℂ)‖ ≤ ‖z-(u : ℂ)‖ := by
  by_cases h0 : z.re<0
  · refine ⟨0,by norm_num,?_⟩
    intro u hu
    have hn := Complex.abs_re_le_norm (z-(u : ℂ))
    simp only [Complex.sub_re,ofReal_re] at hn
    have hneg : z.re-u≤0 := by linarith [hu.1]
    rw [abs_of_nonpos hneg] at hn
    simp only [ofReal_zero,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
    linarith
  by_cases h1 : 1<z.re
  · refine ⟨1,by norm_num,?_⟩
    intro u hu
    have hn := Complex.abs_re_le_norm (z-(u : ℂ))
    simp only [Complex.sub_re,ofReal_re] at hn
    have hpos : 0≤z.re-u := by linarith [hu.2]
    rw [abs_of_nonneg hpos] at hn
    have he : (1 : ℂ)-(u : ℂ)=((1-u : ℝ) : ℂ) := by push_cast; rfl
    rw [ofReal_one,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.2)]
    linarith
  · refine ⟨z.re,⟨le_of_not_gt h0,le_of_not_gt h1⟩,?_⟩
    intro u hu
    simpa only [←ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.sub_re,ofReal_re] using
      Complex.abs_re_le_norm (z-(u : ℂ))

 theorem RealGermBall.compatible {f : ℝ → ℂ} {s t : ℝ}
    (hs : s∈Icc (0 : ℝ) 1) (ht : t∈Icc (0 : ℝ) 1)
    (A : RealGermBall f s) (B : RealGermBall f t) :
    EqOn A.E B.E (ball (s : ℂ) A.r ∩ ball (t : ℂ) B.r) := by
  intro z hz
  let V : Set ℂ := ball (s : ℂ) A.r ∩ ball (t : ℂ) B.r
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  obtain ⟨p,hp,hproj⟩ := exists_interval_projection z
  have hpV : (p : ℂ)∈V := by
    constructor
    · apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact (hproj s hs).trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz.1)
    · apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact (hproj t ht).trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz.2)
  have hpcl : p∈closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hp
  haveI : NeBot (𝓝[Ioo (0 : ℝ) 1] p) := mem_closure_iff_nhdsWithin_neBot.mp hpcl
  have hVp : ∀ᶠ (q : ℝ) in 𝓝[Ioo (0 : ℝ) 1] p, (q : ℂ)∈V :=
    nhdsWithin_le_nhds ((hV.preimage Complex.continuous_ofReal).mem_nhds hpV)
  obtain ⟨q,hqV,hq⟩ := (hVp.and self_mem_nhdsWithin).exists
  have hconn : IsPreconnected V := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have heq := analytic_eq_on_real_interval hV hconn (A.analytic.mono inter_subset_left)
    (B.analytic.mono inter_subset_right) hq hqV (by
      intro r hr hrV
      exact (A.trace r (Ioo_subset_Icc_self hr) hrV.1).trans (B.trace r (Ioo_subset_Icc_self hr) hrV.2).symm)
  exact heq hz

/-- Real-axis analytic germs, including one-sided endpoint germs, glue to one
holomorphic function on a neighborhood of the whole closed parameter interval. -/
theorem exists_analytic_interval_extension (f : ℝ → ℂ)
    (hlocal : ∀ t∈Icc (0 : ℝ) 1, ∃ E : ℂ → ℂ, AnalyticAt ℂ E (t : ℂ) ∧
      (fun r : ℝ => E (r : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] t] f) :
    ∃ U : Set ℂ, ∃ E : ℂ → ℂ, IsOpen U ∧ (∀ t∈Icc (0 : ℝ) 1, (t : ℂ)∈U) ∧
      DifferentiableOn ℂ E U ∧ ∀ t∈Icc (0 : ℝ) 1, E (t : ℂ)=f t := by
  classical
  let T := {t : ℝ // t∈Icc (0 : ℝ) 1}
  have hballs : ∀ t : T, Nonempty (RealGermBall f t.val) := by
    intro t
    obtain ⟨E,hE,he⟩ := hlocal t.val t.property
    exact exists_realGermBall hE he
  let G : ∀ t : T, RealGermBall f t.val := fun t => Classical.choice (hballs t)
  let U : Set ℂ := ⋃ t : T, ball (t.val : ℂ) (G t).r
  let pick : ℂ → T := fun z => if hz : z∈U then
      Classical.choose (show ∃ t : T, z∈ball (t.val : ℂ) (G t).r from mem_iUnion.mp hz)
    else ⟨0,by norm_num⟩
  let E : ℂ → ℂ := fun z => (G (pick z)).E z
  have hpick (z : ℂ) (hz : z∈U) : z∈ball ((pick z).val : ℂ) (G (pick z)).r := by
    dsimp only [pick]
    rw [dif_pos hz]
    exact Classical.choose_spec (show ∃ t : T, z∈ball (t.val : ℂ) (G t).r from mem_iUnion.mp hz)
  have hagree (t : T) (z : ℂ) (hz : z∈ball (t.val : ℂ) (G t).r) : E z=(G t).E z := by
    have hzU : z∈U := mem_iUnion.mpr ⟨t,hz⟩
    exact (G (pick z)).compatible (pick z).property t.property (G t) ⟨hpick z hzU,hz⟩
  refine ⟨U,E,isOpen_iUnion (fun _ => isOpen_ball),?_,?_,?_⟩
  · intro t ht
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,mem_ball_self (G ⟨t,ht⟩).positive⟩
  · intro z hz
    obtain ⟨t,ht⟩ := mem_iUnion.mp hz
    have hev : E =ᶠ[𝓝 z] (G t).E := by
      filter_upwards [isOpen_ball.mem_nhds ht] with w hw
      exact hagree t w hw
    exact ((G t).analytic z ht).differentiableAt.congr_of_eventuallyEq hev |>.differentiableWithinAt
  · intro t ht
    have hcenter : (t : ℂ)∈ball (t : ℂ) (G ⟨t,ht⟩).r := mem_ball_self (G ⟨t,ht⟩).positive
    exact (hagree ⟨t,ht⟩ (t : ℂ) hcenter).trans ((G ⟨t,ht⟩).trace t ht hcenter)

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.exists_analytic_interval_extension
