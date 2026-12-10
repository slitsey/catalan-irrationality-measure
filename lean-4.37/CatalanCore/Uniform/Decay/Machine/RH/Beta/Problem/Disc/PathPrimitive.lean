module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Integrability
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Filter Topology MeasureTheory Complex
open scoped NNReal

/-- The fundamental theorem along a Lipschitz path for a complex primitive with continuous derivative. -/
theorem pathIntegral_eq_sub {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hmap : MapsTo γ (Icc (0 : ℝ) 1) U) (hd : ∀ z ∈ U, HasDerivAt F (G z) z)
    (hc : ContinuousOn G U) : pathIntegral γ G = F (γ 1) - F (γ 0) := by
  let S := γ '' Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.image hγ.continuous
  have hSU : S ⊆ U := by rintro z ⟨s, hs, rfl⟩; exact hmap hs
  obtain ⟨C, hC⟩ := lipschitzOn_compact_of_hasDerivAt hU hS hSU hd hc
  have hcomp : LipschitzOnWith (C * Λ) (fun s => F (γ s)) (Icc (0 : ℝ) 1) :=
    hC.comp hγ.lipschitzOnWith (fun s hs => ⟨s, hs, rfl⟩)
  have hi := pathIntegral_integrable hγ (hc.comp hγ.continuous.continuousOn hmap)
  have hder : ∀ᵐ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun t => F (γ t)) (G (γ s) * deriv γ s) s := by
    filter_upwards [hγ.ae_differentiableAt] with s hs hss
    simpa [Function.comp_def, smul_eq_mul] using
      (hd (γ s) (hmap hss)).complexToReal_fderiv.comp_hasDerivAt s hs.hasDerivAt
  have hproj (L : ℂ →L[ℝ] ℝ) : L (pathIntegral γ G) = L (F (γ 1) - F (γ 0)) := by
    have hL : LipschitzOnWith (‖L‖₊ * (C * Λ)) (fun s => L (F (γ s))) (Set.uIcc (0 : ℝ) 1) := by
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Function.comp_def] using
        L.lipschitz.comp_lipschitzOnWith hcomp
    have hAC := hL.absolutelyContinuousOnInterval
    calc
      _ = ∫ s : ℝ in (0 : ℝ)..1, L (G (γ s) * deriv γ s) :=
        (L.intervalIntegral_comp_comm hi).symm
      _ = ∫ s : ℝ in (0 : ℝ)..1, deriv (fun s => L (F (γ s))) s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hder] with s hs hss
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hss
        have hh := L.hasFDerivAt.comp_hasDerivAt s (hs ⟨hss.1.le, hss.2⟩)
        simpa only [Function.comp_def] using hh.deriv.symm
      _ = L (F (γ 1)) - L (F (γ 0)) := hAC.integral_deriv_eq_sub
      _ = _ := (map_sub L _ _).symm
  exact Complex.ext (hproj Complex.reCLM) (hproj Complex.imCLM)

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
