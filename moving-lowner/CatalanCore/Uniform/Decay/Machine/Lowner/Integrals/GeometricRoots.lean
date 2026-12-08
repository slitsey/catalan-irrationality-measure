module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Lift
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.BetaFlatten

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set

private noncomputable def upperSqrtFormula (z : ℂ) : ℂ :=
  (Real.sqrt ((‖z‖+z.re)/2) : ℂ)+(Real.sqrt ((‖z‖-z.re)/2) : ℂ)*Complex.I

/-- Principal square roots extend continuously to the entire real boundary from above. -/
theorem sqrt_continuousOn_closedUpper : ContinuousOn Complex.sqrt {z : ℂ | 0≤z.im} := by
  have hc : Continuous upperSqrtFormula := by unfold upperSqrtFormula; fun_prop
  apply hc.continuousOn.congr
  intro z hz
  change 0≤z.im at hz
  rw [Complex.sqrt_eq_real_add_ite,if_pos hz]
  simp [upperSqrtFormula]

 theorem sqrt_comp_continuousOn {g : ℝ→ℂ} {s : Set ℝ} (hg : ContinuousOn g s)
    (hu : ∀t∈s,0≤(g t).im) : ContinuousOn (fun t=>Complex.sqrt (g t)) s := by
  simpa only [Function.comp_def] using sqrt_continuousOn_closedUpper.comp hg hu

 theorem complexSqrt_ne_zero {z : ℂ} (hz : z≠0) : Complex.sqrt z≠0 := by
  intro hs
  have hsq := complexSqrt_square z
  rw [hs,zero_pow (by decide : (2 : ℕ)≠0)] at hsq
  exact hz hsq.symm

noncomputable def realRootProduct (rs : List ℝ) (z : ℂ) : ℂ :=
  (rs.map fun r : ℝ=>Complex.sqrt (z-(r : ℂ))).prod

 theorem realRootProduct_square (rs : List ℝ) (z : ℂ) :
    realRootProduct rs z^2=(rs.map fun r : ℝ=>z-(r : ℂ)).prod := by
  induction rs with
  | nil => simp [realRootProduct]
  | cons r rs ih =>
    simp only [realRootProduct,List.map_cons,List.prod_cons,mul_pow,complexSqrt_square] at ih ⊢
    rw [ih]

 theorem realRootProduct_ne_zero (rs : List ℝ) (z : ℂ)
    (h : ∀r∈rs,z≠(r : ℂ)) : realRootProduct rs z≠0 := by
  unfold realRootProduct
  apply List.prod_ne_zero
  intro hv
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hv
  exact complexSqrt_ne_zero (sub_ne_zero.mpr (h r hr)) he

 theorem realRootProduct_continuousOn (rs : List ℝ) {g : ℝ→ℂ} {s : Set ℝ}
    (hg : ContinuousOn g s) (hu : ∀t∈s,0≤(g t).im) :
    ContinuousOn (fun t=>realRootProduct rs (g t)) s := by
  induction rs with
  | nil => simpa [realRootProduct] using (continuousOn_const : ContinuousOn (fun _ : ℝ=>(1 : ℂ)) s)
  | cons r rs ih =>
    have hr : ContinuousOn (fun t=>Complex.sqrt (g t-(r : ℂ))) s :=
      sqrt_comp_continuousOn (hg.sub continuousOn_const) (by
        intro t ht
        simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hu t ht)
    simpa only [realRootProduct,List.map_cons,List.prod_cons] using hr.fun_mul ih

 theorem betaTime_zero (m : ℕ) : betaTime m 0=0 := by simp [betaTime]
 theorem betaTime_one (m : ℕ) (hm : 0<m) : betaTime m 1=1 := by simp [betaTime,ne_of_gt hm]

 theorem betaTime_mem_Icc (m : ℕ) (hm : 0<m) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    betaTime m t∈Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht.1 with he|he
  · rw [← he,betaTime_zero]; exact ⟨le_rfl,zero_le_one⟩
  rcases lt_or_eq_of_le ht.2 with hf|hf
  · exact ⟨(betaTime_mem_Ioo m hm ⟨he,hf⟩).1.le,(betaTime_mem_Ioo m hm ⟨he,hf⟩).2.le⟩
  · rw [hf,betaTime_one m hm]; exact ⟨zero_le_one,le_rfl⟩

 theorem betaTime_continuous (m : ℕ) : Continuous (betaTime m) := by unfold betaTime; fun_prop
 theorem betaTipFactor_continuous (m : ℕ) : Continuous (betaTipFactor m) := by
  induction m with
  | zero => simpa [betaTipFactor] using (continuous_const : Continuous (fun _ : ℝ=>(0 : ℝ)))
  | succ m ih =>
    have hc : Continuous (fun t : ℝ=>((m+1 : ℕ) : ℝ)*(1-t)^m) := by fun_prop
    simpa only [betaTipFactor] using ih.fun_add hc

 theorem betaTipFactor_pos (m : ℕ) (hm : 0<m) {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) :
    0<betaTipFactor m t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  exact lt_of_lt_of_le zero_lt_one (betaTipFactor_ge_one k t ht)

end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals

