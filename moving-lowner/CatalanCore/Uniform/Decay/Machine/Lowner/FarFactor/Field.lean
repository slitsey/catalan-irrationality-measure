module

public import CatalanCore.Uniform.Decay.Machine.Lowner.EndpointFields
public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.OneVariable

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy

/-- Positive compact node charge has a globally bounded negative logarithmic
part. Thus no logarithmic loss is needed in the contour coercivity bound. -/
theorem frozenPotential_bounded_below (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    ∃ A : ℝ,0≤A ∧ ∀ z : ℂ,-A≤(frozen D).potential pt z := by
  obtain ⟨b,A,h⟩ := SolvesAux.nodes_ball D
  haveI := SolvesAux.finite_of_ball h
  refine ⟨|A|,abs_nonneg _,?_⟩
  intro z
  rw [frozen_potential,potC_sub_potTrunc h (by norm_num : (0:ℝ)<1) z]
  have ht : 0≤potTrunc D.nodeMeasure 1 z :=
    integral_nonneg (fun u=>Real.log_nonneg (le_max_right _ _))
  have hr := integral_regC_le h (by norm_num : (0:ℝ)<1) z
  norm_num at hr
  linarith [le_abs_self A]

 theorem vertical_tail_norm_control {γ : ℝ → ℂ}
    (hγ : LocallyLipschitzOn (Ici 0) γ) {T : ℝ} (hT : 0<T) (b : ℂ)
    (htail : ∀ t≥T,γ t=b+((t-T:ℝ):ℂ)*Complex.I) :
    ∃ B : ℝ,0≤B ∧ ∀ s∈(reflectedContour γ).support,‖s.1‖≤|s.1.im|+B := by
  have hc : ContinuousOn γ (Icc 0 T) := hγ.continuousOn.mono (fun t ht=>ht.1)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hT.le⟩ hc.norm
  let B : ℝ := ‖γ u‖+‖b‖
  have hB : 0≤B := by dsimp [B];positivity
  have hreal (t : ℝ) (ht : 0<t) : |(γ t).re|≤B := by
    by_cases htT : t≤T
    · have hh := hmax (show t∈Icc (0:ℝ) T from ⟨ht.le,htT⟩)
      change ‖γ t‖≤‖γ u‖ at hh
      exact (Complex.abs_re_le_norm _).trans (hh.trans (by dsimp [B];linarith [norm_nonneg b]))
    · rw [htail t (le_of_not_ge htT)]
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,
        Complex.ofReal_im,Complex.I_im,zero_mul,sub_self,add_zero]
      exact (Complex.abs_re_le_norm b).trans (by dsimp [B];linarith [norm_nonneg (γ u)])
  refine ⟨B,hB,?_⟩
  rintro s ⟨q,hq,t,ht,rfl⟩
  simp only [reflectedContour,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · have hh := Complex.norm_le_abs_re_add_abs_im (γ t)
    change ‖γ t‖≤|(γ t).im|+B
    linarith [hreal t ht]
  · change ‖star (γ t)‖≤|(star (γ t)).im|+B
    simp only [Complex.star_def,Complex.norm_conj,Complex.conj_im,abs_neg]
    have hh := Complex.norm_le_abs_re_add_abs_im (γ t)
    linarith [hreal t ht]

/-- Physical continuum fields grow linearly in norm on every allowed contour. -/
theorem allowed_continuumField_coercive (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) :
    ∃ d : ℝ,∀ s∈Γ.support,2*Real.pi*‖s.1‖-d≤continuumField D pt s.1 := by
  obtain ⟨A,hA,hpot⟩ := frozenPotential_bounded_below D pt
  obtain ⟨γ,hγ,hzero,hpos,hcone,⟨T,hT,b,hb,htail⟩,rfl⟩ := hΓ.2.2
  obtain ⟨B,hB,hcontrol⟩ := vertical_tail_norm_control hγ hT b htail
  refine ⟨2*Real.pi*B+2*A,?_⟩
  intro s hs
  have hh := mul_le_mul_of_nonneg_left (hcontrol s hs) (show (0:ℝ)≤2*Real.pi by positivity)
  dsimp [continuumField]
  linarith [hpot s.1]

 theorem continuumField_segment_bounded (D : ClassDRationalDesign) (pt : ℕ → ℝ) (b : ℂ) :
    ∃ M : ℝ,∀ t∈Icc (0:ℝ) 1,continuumField D pt (b+(t:ℂ)*Complex.I)≤M := by
  have hc : Continuous (fun t:ℝ=>continuumField D pt (b+(t:ℂ)*Complex.I)) :=
    (continuumField_continuous D pt).comp (by fun_prop)
  obtain ⟨t,ht,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn ⟨0,by norm_num,by norm_num⟩ hc.continuousOn
  exact ⟨_,fun u hu=>hmax hu⟩

#print axioms allowed_continuumField_coercive
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor


