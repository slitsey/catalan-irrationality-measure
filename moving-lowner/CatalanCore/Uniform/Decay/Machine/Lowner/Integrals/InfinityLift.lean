module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityDescriptor
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteLift

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Filter Topology CoverAux

noncomputable def path (g : InfinityFactors) (m : ℕ) (t : ℝ) : ℂ :=
  g.compactNum m t/(compactDen m t : ℂ)
noncomputable def liftedPath (g : InfinityFactors) (m : ℕ) (t : ℝ) : ℂ :=
  coverLift g.ξ g.η (g.path m t)

 theorem path_eq (g : InfinityFactors) (m : ℕ) {t : ℝ} (hD : compactDen m t≠0) :
    g.path m t=upperTip g.ξ g.η+(betaTime m t/compactDen m t : ℝ) := by
  unfold path compactNum
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hD]

 theorem Valid.path_im {g : InfinityFactors} (h : g.Valid) (m : ℕ) {t : ℝ} (ht : t∈Ico (0 : ℝ) 1) :
    (g.path m t).im=g.η := by
  rw [path_eq g m (ne_of_gt (compactDen_pos m ⟨ht.1,ht.2.le⟩ ht.2.ne))]
  simp [upperTip]

 theorem path_hasDerivAt (g : InfinityFactors) (m : ℕ) (hm : 0<m) {t : ℝ}
    (hD : compactDen m t≠0) :
    HasDerivAt (g.path m) (((m : ℝ)*(m+1)*t*(1-t)^(m-1)/(compactDen m t)^2 : ℝ) : ℂ) t := by
  have hb := betaTime_hasDerivAt m hm t
  have hd : HasDerivAt (compactDen m) (-((m : ℝ)*(m+1)*t*(1-t)^(m-1))) t := hb.const_sub 1
  have hh := ((hb.div hd hD).ofReal_comp).const_add (upperTip g.ξ g.η)
  have he : (fun s=>upperTip g.ξ g.η+(betaTime m s/compactDen m s : ℝ)) =ᶠ[𝓝 t] g.path m := by
    filter_upwards [(compactDen_continuous m).continuousAt.eventually_ne hD] with s hs
    exact (path_eq g m hs).symm
  apply HasDerivAt.congr_of_eventuallyEq _ he.symm
  convert hh using 1
  push_cast
  unfold compactDen
  push_cast
  ring

 theorem Valid.path_continuousAt {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Ico (0 : ℝ) 1) : ContinuousAt (g.path m) t :=
  (path_hasDerivAt g m hm (ne_of_gt (compactDen_pos m ⟨ht.1,ht.2.le⟩ ht.2.ne))).continuousAt

 theorem Valid.liftedPath_continuousAt {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Ico (0 : ℝ) 1) : ContinuousAt (g.liftedPath m) t := by
  have hz := h.path_continuousAt m hm ht
  have hD := compactDen_pos m ⟨ht.1,ht.2.le⟩ ht.2.ne
  have hu : 0≤(g.path m t-upperTip g.ξ g.η).re := by
    rw [path_eq g m (ne_of_gt hD)]
    simp only [add_sub_cancel_left,Complex.ofReal_re]
    exact div_nonneg (betaTime_mem_Icc m hm ⟨ht.1,ht.2.le⟩).1 hD.le
  have hl : 0<(g.path m t-lowerTip g.ξ g.η).im := by
    simp only [Complex.sub_im,h.path_im m ht,lowerTip,Complex.sub_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,sub_zero]
    linarith [h.eta_pos]
  have hs1 := ContinuousAt.comp (f := fun s : ℝ=>g.path m s-upperTip g.ξ g.η) (g := Complex.sqrt) (x := t)
    (Complex.continuousAt_sqrt (Or.inl hu)) (hz.sub continuousAt_const)
  have hs2 := ContinuousAt.comp (f := fun s : ℝ=>g.path m s-lowerTip g.ξ g.η) (g := Complex.sqrt) (x := t)
    (Complex.continuousAt_sqrt (Or.inr (ne_of_gt hl))) (hz.sub continuousAt_const)
  exact ((hz.sub continuousAt_const).add (hs1.mul hs2)).div_const _

 theorem Valid.liftedPath_differentiableAt {g : InfinityFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (g.liftedPath m) t := by
  have hD := compactDen_pos m (Ioo_subset_Icc_self ht) ht.2.ne
  have hz := path_hasDerivAt g m hm (ne_of_gt hD)
  have hu : g.path m t-upperTip g.ξ g.η∈slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [path_eq g m (ne_of_gt hD)]
    simp only [add_sub_cancel_left,Complex.ofReal_re]
    exact div_pos (betaTime_mem_Ioo m hm ht).1 hD
  have hl : g.path m t-lowerTip g.ξ g.η∈slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    have hi : (g.path m t-lowerTip g.ξ g.η).im=2*g.η := by
      simp [Complex.sub_im,h.path_im m ⟨ht.1.le,ht.2⟩,lowerTip]
      <;> ring
    rw [hi]
    exact ne_of_gt (by linarith [h.eta_pos])
  have hs1 := ((Complex.hasDerivAt_sqrt hu).scomp t (hz.sub_const (upperTip g.ξ g.η))).differentiableAt
  have hs2 := ((Complex.hasDerivAt_sqrt hl).scomp t (hz.sub_const (lowerTip g.ξ g.η))).differentiableAt
  exact ((hz.differentiableAt.sub_const _).add (hs1.mul hs2)).div_const _

 theorem Valid.liftedPath_upper {g : InfinityFactors} (h : g.Valid) (m : ℕ)
    {t : ℝ} (ht : t∈Ico (0 : ℝ) 1) : g.liftedPath m t∈upper :=
  coverLift_mem_upper g.ξ g.η h.eta_pos (by rw [h.path_im m ht]; exact h.eta_pos)

 theorem Valid.liftedPath_tip {g : InfinityFactors} (h : g.Valid) (m : ℕ) : g.liftedPath m 0=I := by
  simp [liftedPath,path,compactNum,compactDen,betaTime_zero,coverLift_tip g.ξ g.η (ne_of_gt h.eta_pos)]

#print axioms Valid.liftedPath_differentiableAt
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
