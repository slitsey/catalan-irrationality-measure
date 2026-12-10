module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Linear
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Root

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory
open scoped NNReal

theorem root_conj {z : ℂ} (hz : z ∈ rootDomain) :
    root (starRingEnd ℂ z) = starRingEnd ℂ (root z) := by
  have he : (starRingEnd ℂ) (1/2:ℂ) = (1/2:ℂ) := by
    apply Complex.ext <;> norm_num
  have hb : 1-(starRingEnd ℂ z)^2 = starRingEnd ℂ (1-z^2) := by
    simp only [map_sub,map_one,map_pow]
  dsimp [root]
  rw [hb, Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hz), he]
theorem pathIntegral_reflected {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    {f : ℂ → ℂ} (hc : ContinuousOn (fun s => f (γ s)) (Icc (0:ℝ) 1))
    (hf : ∀ s ∈ Icc (0:ℝ) 1, f (starRingEnd ℂ (γ s)) = starRingEnd ℂ (f (γ s))) :
    pathIntegral (reflectedPath γ) f = starRingEnd ℂ (pathIntegral γ f) := by
  have hi := pathIntegral_integrable hγ hc
  calc
    _ = ∫ s : ℝ in (0:ℝ)..1, starRingEnd ℂ (f (γ s) * deriv γ s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
      change f (star (γ s)) * deriv (fun t => star (γ t)) s = _
      rw [deriv.star]
      change f (starRingEnd ℂ (γ s)) * starRingEnd ℂ (deriv γ s) = starRingEnd ℂ (f (γ s) * deriv γ s)
      rw [hf s hs, map_mul]
    _ = _ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hi

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
