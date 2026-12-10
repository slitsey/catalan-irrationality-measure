module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteDescriptor
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
open Complex Set Filter Topology CoverAux

noncomputable def liftedPath (g : FiniteFactors) (m : ℕ) (t : ℝ) : ℂ := coverLift g.ξ g.η (g.path m t)
noncomputable def liftedEndpoint (g : FiniteFactors) : ℝ := (coverLift g.ξ g.η (g.q : ℂ)).re

 theorem Valid.path_im_pos {g : FiniteFactors} (h : g.Valid) (m : ℕ) {t : ℝ}
    (ht : t∈Ico (0 : ℝ) 1) : 0<(g.path m t).im := by
  have hu : 0<1-t := by linarith [ht.2]
  have hf : 0<1+(m : ℝ)*t := by have hh := mul_nonneg (Nat.cast_nonneg m) ht.1; linarith
  rw [path_im]
  apply mul_pos h.eta_pos
  simpa only [betaTime,sub_sub_cancel] using mul_pos (pow_pos hu m) hf

 theorem Valid.path_sub_tip_im_neg {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Ioc (0 : ℝ) 1) : (g.path m t-upperTip g.ξ g.η).im<0 := by
  have hb : 0<betaTime m t := by
    rw [betaTime_factor]
    exact mul_pos (sq_pos_of_pos ht.1) (betaTipFactor_pos m hm ⟨ht.1.le,ht.2⟩)
  have hi := path_im g m t
  simp only [Complex.sub_im,upperTip,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add]
  nlinarith [mul_pos h.eta_pos hb]

 theorem path_hasDerivAt (g : FiniteFactors) (m : ℕ) (hm : 0<m) (t : ℝ) :
    HasDerivAt (g.path m)
      (((m : ℝ)*(m+1)*t*(1-t)^(m-1) : ℝ) *((g.q : ℂ)-upperTip g.ξ g.η)) t := by
  exact ((betaTime_hasDerivAt m hm t).ofReal_comp.mul_const _).const_add _

 theorem Valid.liftedPath_continuousAt {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (0 : ℝ) 1) : ContinuousAt (g.liftedPath m) t := by
  have hz := (path_continuous g m).continuousAt (x := t)
  have hu : ContinuousAt (fun s=>Complex.sqrt (g.path m s-upperTip g.ξ g.η)) t := by
    apply ContinuousAt.comp (f := fun s : ℝ=>g.path m s-upperTip g.ξ g.η) (g := Complex.sqrt) (x := t)
    · apply Complex.continuousAt_sqrt
      by_cases he : t=0
      · left
        subst t
        simp [path,betaTime_zero]
      · right
        exact ne_of_lt (h.path_sub_tip_im_neg m hm ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2⟩)
    · exact hz.sub continuousAt_const
  have hl : ContinuousAt (fun s=>Complex.sqrt (g.path m s-lowerTip g.ξ g.η)) t :=
    ContinuousAt.comp (f := fun s : ℝ=>g.path m s-lowerTip g.ξ g.η) (g := Complex.sqrt) (x := t)
      (Complex.continuousAt_sqrt (Or.inr (ne_of_gt (h.path_sub_lower_im m hm ht))))
      (hz.sub continuousAt_const)
  exact ((hz.sub continuousAt_const).add (hu.mul hl)).div_const _

 theorem Valid.liftedPath_differentiableAt {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (g.liftedPath m) t := by
  have hz := path_hasDerivAt g m hm t
  have hu : g.path m t-upperTip g.ξ g.η∈slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_lt (h.path_sub_tip_im_neg m hm ⟨ht.1,ht.2.le⟩)))
  have hl : g.path m t-lowerTip g.ξ g.η∈slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (h.path_sub_lower_im m hm (Ioo_subset_Icc_self ht))))
  have hsu := ((Complex.hasDerivAt_sqrt hu).scomp t (hz.sub_const (upperTip g.ξ g.η))).differentiableAt
  have hsl := ((Complex.hasDerivAt_sqrt hl).scomp t (hz.sub_const (lowerTip g.ξ g.η))).differentiableAt
  exact ((hz.differentiableAt.sub_const _).add (hsu.mul hsl)).div_const _

 theorem Valid.liftedPath_upper {g : FiniteFactors} (h : g.Valid) (m : ℕ)
    {t : ℝ} (ht : t∈Ioo (0 : ℝ) 1) : g.liftedPath m t∈upper :=
  coverLift_mem_upper g.ξ g.η h.eta_pos (h.path_im_pos m ⟨ht.1.le,ht.2⟩)

 theorem Valid.endpoint_cast {g : FiniteFactors} (h : g.Valid) :
    (g.liftedEndpoint : ℂ)=coverLift g.ξ g.η (g.q : ℂ) := by
  let w := coverLift g.ξ g.η (g.q : ℂ)
  have hw : w≠0 := coverLift_ne_zero g.ξ g.η _ (ne_of_gt h.eta_pos)
  have hp : 0<Complex.normSq w := Complex.normSq_pos.mpr hw
  have he := projection_im g.ξ g.η w
  rw [projection_coverLift g.ξ g.η _ (ne_of_gt h.eta_pos)] at he
  simp only [Complex.ofReal_im] at he
  have hi : w.im=0 := by
    have he' : w.im+w.im/Complex.normSq w=0 := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt (half_pos h.eta_pos))
    have hprod : w.im*(Complex.normSq w+1)=0 := by
      field_simp [ne_of_gt hp] at he'
      linear_combination he'
    exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt (by linarith : 0<Complex.normSq w+1))
  apply Complex.ext
  · rfl
  · simpa using hi.symm

 theorem Valid.endpoint_ne_zero {g : FiniteFactors} (h : g.Valid) : g.liftedEndpoint≠0 := by
  intro hz
  have he := h.endpoint_cast
  rw [hz,Complex.ofReal_zero] at he
  exact coverLift_ne_zero g.ξ g.η (g.q : ℂ) (ne_of_gt h.eta_pos) he.symm

 theorem Valid.liftedPath_tip {g : FiniteFactors} (h : g.Valid) (m : ℕ) : g.liftedPath m 0=I := by
  simp [liftedPath,path,betaTime_zero,coverLift_tip g.ξ g.η (ne_of_gt h.eta_pos)]
 theorem Valid.liftedPath_endpoint {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m) :
    g.liftedPath m 1=(g.liftedEndpoint : ℂ) := by
  rw [liftedPath,path_one g m hm,h.endpoint_cast]

 theorem Valid.liftedPath_tendsto_tip {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m) :
    Tendsto (g.liftedPath m) (𝓝[>] (0 : ℝ)) (𝓝 I) := by
  have hc := h.liftedPath_continuousAt m hm (show (0 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
  simpa only [h.liftedPath_tip m] using hc.tendsto.mono_left nhdsWithin_le_nhds
 theorem Valid.liftedPath_tendsto_endpoint {g : FiniteFactors} (h : g.Valid) (m : ℕ) (hm : 0<m) :
    Tendsto (g.liftedPath m) (𝓝[<] (1 : ℝ)) (𝓝[upper] (g.liftedEndpoint : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have hc := h.liftedPath_continuousAt m hm (show (1 : ℝ)∈Icc 0 1 by constructor <;> norm_num)
    simpa only [h.liftedPath_endpoint m hm] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ)<1 by norm_num)] with t ht
    exact h.liftedPath_upper m ht

#print axioms Valid.liftedPath_tendsto_endpoint
#print axioms Valid.liftedPath_differentiableAt
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteFactors
