module
public import CatalanCore.Uniform.Decay.Machine.Lowner.CurveFTC
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set

/-- Path transport uses only local Lipschitz regularity, including at the ends. -/
theorem primitive_integral_path {γ : ℝ → ℂ} {F f : ℂ → ℂ} {a b : ℝ}
    (hγ : LocallyLipschitzOn (uIcc a b) γ)
    (hF : LocallyLipschitzOn (γ '' uIcc a b) F)
    (hdF : ∀ t ∈ uIcc a b, HasDerivAt F (f (γ t)) (γ t)) :
    (∫ t in a..b, f (γ t) * deriv γ t) = F (γ b) - F (γ a) := by
  obtain ⟨K, hK⟩ := hγ.exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hγac := hK.absolutelyContinuousOnInterval
  obtain ⟨L, hL⟩ := hF.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn)
  have hFac := hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγac
  obtain ⟨g, _, hg⟩ := complex_ac_derivative hγac
  have hder : ∀ᵐ t, t ∈ uIcc a b →
      deriv (F ∘ γ) t = f (γ t) * deriv γ t := by
    filter_upwards [hg] with t ht htab
    have hγd := ht htab
    have h := ((hdF t htab).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγd
    have hh := h.deriv
    rw [hγd.deriv]
    simpa [mul_comm] using hh
  calc
    _ = ∫ t in a..b, deriv (F ∘ γ) t := intervalIntegral.integral_congr_ae
      (hder.mono fun t ht h => (ht (uIoc_subset_uIcc h)).symm)
    _ = _ := complex_ac_integral_deriv_eq_sub hFac

end CatalanCore.Uniform.Decay.Machine.Lowner

