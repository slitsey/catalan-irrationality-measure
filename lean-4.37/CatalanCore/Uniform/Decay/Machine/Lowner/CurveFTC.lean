module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set

/-- Fundamental theorem for a complex absolutely continuous path, with its
almost-everywhere derivative supplied explicitly. -/
theorem complex_ac_integral_eq_sub {f f' : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (f' t) t)
    (hi : IntervalIntegrable f' volume a b) :
    (∫ t in a..b, f' t) = f b - f a := by
  have hr := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hm := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hdr : ∀ᵐ t, t ∈ uIcc a b → deriv (fun s => (f s).re) t = (f' t).re := by
    filter_upwards [hd] with t ht htab
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ht htab)).deriv
  have hdm : ∀ᵐ t, t ∈ uIcc a b → deriv (fun s => (f s).im) t = (f' t).im := by
    filter_upwards [hd] with t ht htab
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ht htab)).deriv
  apply Complex.ext
  · change Complex.reCLM (∫ t in a..b, f' t) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
    calc
      _ = ∫ t in a..b, deriv (fun s => (f s).re) t :=
        intervalIntegral.integral_congr_ae (hdr.mono fun t ht h => (ht (uIoc_subset_uIcc h)).symm)
      _ = _ := hr.integral_deriv_eq_sub
  · change Complex.imCLM (∫ t in a..b, f' t) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm hi]
    calc
      _ = ∫ t in a..b, deriv (fun s => (f s).im) t :=
        intervalIntegral.integral_congr_ae (hdm.mono fun t ht h => (ht (uIoc_subset_uIcc h)).symm)
      _ = _ := hm.integral_deriv_eq_sub

theorem complex_ac_derivative {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∃ g : ℝ → ℂ, IntervalIntegrable g volume a b ∧
      ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (g t) t := by
  have hr := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hm := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  let r := fun t => deriv (fun s => (f s).re) t
  let m := fun t => deriv (fun s => (f s).im) t
  have hir : IntervalIntegrable (fun t => (r t : ℂ)) volume a b :=
    intervalIntegrable_iff.2 (Complex.ofRealCLM.integrable_comp hr.intervalIntegrable_deriv.def')
  have him : IntervalIntegrable (fun t => (m t : ℂ)) volume a b :=
    intervalIntegrable_iff.2 (Complex.ofRealCLM.integrable_comp hm.intervalIntegrable_deriv.def')
  refine ⟨fun t => (r t : ℂ) + (m t : ℂ) * Complex.I, hir.add (him.mul_const _), ?_⟩
  filter_upwards [hr.ae_differentiableAt, hm.ae_differentiableAt] with t hrt hmt ht
  have hd := ((hrt ht).hasDerivAt.ofReal_comp).add (((hmt ht).hasDerivAt.ofReal_comp).mul_const Complex.I)
  have he : (fun s => ((f s).re : ℂ) + ((f s).im : ℂ) * Complex.I) = f := by
    funext s
    exact Complex.re_add_im (f s)
  change HasDerivAt (fun s => ((f s).re : ℂ) + ((f s).im : ℂ) * Complex.I)
    ((r t : ℂ) + (m t : ℂ) * Complex.I) t at hd
  rw [he] at hd
  exact hd

theorem complex_ac_integral_deriv_eq_sub {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    (∫ t in a..b, deriv f t) = f b - f a := by
  obtain ⟨g, hi, hd⟩ := complex_ac_derivative hf
  calc
    _ = ∫ t in a..b, g t := intervalIntegral.integral_congr_ae
      (hd.mono fun t ht h => (ht (uIoc_subset_uIcc h)).deriv)
    _ = _ := complex_ac_integral_eq_sub hf hd hi
theorem complex_ac_intervalIntegrable_deriv {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) : IntervalIntegrable (deriv f) volume a b := by
  obtain ⟨g, hi, hd⟩ := complex_ac_derivative hf
  exact hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2
    (hd.mono fun t ht h => (ht (uIoc_subset_uIcc h)).deriv.symm))
end CatalanCore.Uniform.Decay.Machine.Lowner




