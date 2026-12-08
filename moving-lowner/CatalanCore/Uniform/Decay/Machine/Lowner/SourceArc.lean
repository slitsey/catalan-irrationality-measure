module
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourceMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.ReflectedMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Metadata
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class ClassDPhysicalPaths
open Pointwise
open scoped ENNReal BigOperators

theorem source_lintegral_branches {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (F : ArcLabel D → ℝ≥0∞) :
    (∫⁻ q, F q ∂groupedSourceMeasure D P r) =
      (∫⁻ t in Ioi (0 : ℝ), F (Sum.inl (Sum.inl t))) +
      (∫⁻ t in Ioi (0 : ℝ), F (Sum.inl (Sum.inr t))) +
      ∑ q ∈ groupedResidueLabels D r P.crossing, F (Sum.inr q) :=
  FiniteSource.lintegral_branches (groupedResidueLabels D r P.crossing) F

theorem arcDensity_upper (D : ClassDRationalDesign) (γ : ℝ → ℂ) {n : ℕ} (hn : 0<n) (t : ℝ) :
    arcDensity D γ n (Sum.inl (Sum.inl t)) = ‖deriv γ t‖ := by
  simp only [arcDensity, Sum.elim_inl, deriv_const_mul_field, norm_mul, Complex.norm_natCast]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

theorem arcDensity_lower (D : ClassDRationalDesign) (γ : ℝ → ℂ) {n : ℕ} (hn : 0<n) (t : ℝ) :
    arcDensity D γ n (Sum.inl (Sum.inr t)) = ‖deriv γ t‖ := by
  simp only [arcDensity, Sum.elim_inl, Sum.elim_inr, deriv_const_mul_field, norm_mul,
    Complex.norm_natCast, deriv.star', norm_star]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')

theorem source_config_lintegral {D : ClassDRationalDesign} (P : ClassDPhysicalPaths D)
    (r : ℕ) (γ : ℝ → ℂ) (hγ : LocallyLipschitzOn (Ici 0) γ) (x : ℝ)
    {n : ℕ} (hn : 0<n) (F : Site → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, ENNReal.ofReal (arcDensity D γ n q)*F (configSite D γ x n q) ∂groupedSourceMeasure D P r) =
      (∫⁻ s, F s ∂(reflectedContour γ).measure) +
        ∑ q ∈ groupedResidueLabels D r P.crossing, F (configSite D γ x n (Sum.inr q)) := by
  rw [source_lintegral_branches, reflectedContour_lintegral hγ F hF]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [arcDensity_upper D γ hn, arcDensity_lower D γ hn,
    configSite, scaledConfig, configHelper, Sum.elim_inl, Sum.elim_inr,
    mul_div_cancel_left₀ _ hnC, arcDensity, ENNReal.ofReal_one, one_mul]
  simp only [deriv_const_mul_field, norm_mul, Complex.norm_natCast, deriv.star',
    norm_star, mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]

#print axioms source_config_lintegral
end CatalanCore.Uniform.Decay.Machine.Lowner

