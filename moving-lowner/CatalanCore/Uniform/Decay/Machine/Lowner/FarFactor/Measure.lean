module

public import CatalanCore.Uniform.Decay.Machine.Lowner.AllowedMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Field
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open Set Filter MeasureTheory
open scoped ENNReal Topology

 theorem vertical_tail_deriv {γ : ℝ → ℂ} {T t : ℝ} (b : ℂ)
    (htail : ∀ s≥T,γ s=b+((s-T:ℝ):ℂ)*Complex.I) (ht : T<t) : deriv γ t=Complex.I := by
  have he : γ =ᶠ[𝓝 t] (fun s:ℝ=>b+((s-T:ℝ):ℂ)*Complex.I) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact htail s hs.le
  rw [he.deriv_eq]
  have hd := (((Complex.ofRealCLM.hasDerivAt (x:=t)).sub_const (T:ℂ)).mul_const Complex.I).const_add b
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul,← Complex.ofReal_sub] using hd.deriv

 theorem path_exp_norm_integrable {γ : ℝ → ℂ} (hγ : LocallyLipschitzOn (Ici 0) γ)
    {T : ℝ} (hT : 0<T) (b : ℂ)
    (htail : ∀ t≥T,γ t=b+((t-T:ℝ):ℂ)*Complex.I) :
    IntegrableOn (fun t=>‖deriv γ t‖*Real.exp (-‖γ t‖)) (Ioi (0:ℝ)) := by
  have hc : LocallyLipschitzOn (uIcc 0 T) γ :=
    hγ.mono (by rw [uIcc_of_le hT.le];exact Icc_subset_Ici_self)
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hder := complex_ac_intervalIntegrable_deriv hK.absolutelyContinuousOnInterval
  have hdi : IntegrableOn (deriv γ) (Icc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hder
  have hccont : ContinuousOn γ (Icc (0:ℝ) T) := hγ.continuousOn.mono (fun t ht=>ht.1)
  have hhead : IntegrableOn (fun t=>‖deriv γ t‖*Real.exp (-‖γ t‖)) (Icc 0 T) := by
    apply hdi.norm.mono'
    · exact (measurable_deriv γ).norm.aestronglyMeasurable.mul
        ((Real.continuous_exp.comp_continuousOn hccont.norm.neg).aestronglyMeasurable measurableSet_Icc)
    · filter_upwards [] with t
      rw [Real.norm_of_nonneg (by positivity)]
      have hh : Real.exp (-‖γ t‖)≤1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg (γ t)])
      exact mul_le_of_le_one_right (norm_nonneg _) hh
  have htailInt : IntegrableOn (fun t=>‖deriv γ t‖*Real.exp (-‖γ t‖)) (Ioi T) := by
    have hmajor := (integrableOn_exp_neg_Ioi T).const_mul (Real.exp (T-b.im))
    apply hmajor.mono'
    · have htcont : ContinuousOn γ (Ioi T) := hγ.continuousOn.mono (fun t ht=>show 0≤t from hT.le.trans (show T≤t from (show T<t from ht).le))
      exact (measurable_deriv γ).norm.aestronglyMeasurable.mul
        ((Real.continuous_exp.comp_continuousOn htcont.norm.neg).aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (by positivity),vertical_tail_deriv b htail ht,Complex.norm_I,one_mul,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := Complex.im_le_norm (γ t)
      rw [htail t ht.le] at hh
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,mul_one,
        Complex.ofReal_im,Complex.I_re,mul_zero,add_zero] at hh
      rw [← htail t ht.le] at hh
      linarith
  exact (hhead.union htailInt).mono_set (by
    intro t ht
    by_cases h : t≤T
    · exact Or.inl ⟨ht.le,h⟩
    · exact Or.inr (lt_of_not_ge h))

 theorem allowed_exp_norm_finite (D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign)
    (pt : ℕ → ℝ) (Γ : Contour) (hΓ : AllowedContour D pt Γ) :
    (∫⁻ s,ENNReal.ofReal (Real.exp (-‖s.1‖)) ∂Γ.measure)<∞ := by
  obtain ⟨γ,hγ,hzero,hpos,hcone,⟨T,hT,b,hb,htail⟩,rfl⟩ := hΓ.2.2
  have hi := path_exp_norm_integrable hγ hT b htail
  have hfin := (hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral
  have hnonneg (t : ℝ) : 0≤‖deriv γ t‖*Real.exp (-‖γ t‖) := by positivity
  simp only [Real.norm_of_nonneg (hnonneg _),ENNReal.ofReal_mul (norm_nonneg _)] at hfin
  rw [reflectedContour_lintegral hγ _ (by fun_prop)]
  simp only [Complex.star_def,Complex.norm_conj]
  exact ENNReal.add_lt_top.mpr ⟨hfin,hfin⟩

#print axioms allowed_exp_norm_finite
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor





