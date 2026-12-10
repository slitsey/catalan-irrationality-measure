module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Integrability

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set MeasureTheory
open scoped NNReal

theorem pathIntegral_congr {γ : ℝ → ℂ} {f g : ℂ → ℂ}
    (h : ∀ s ∈ Icc (0:ℝ) 1, f (γ s) = g (γ s)) : pathIntegral γ f = pathIntegral γ g := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
  change f (γ s) * deriv γ s = g (γ s) * deriv γ s
  rw [h s hs]

theorem contourIntegral_congr {γ : ℝ → ℂ} {f g : ℂ → ℂ}
    (h : ∀ z ∈ loop γ, f z = g z) : contourIntegral γ f = contourIntegral γ g := by
  unfold contourIntegral
  rw [pathIntegral_congr (fun s hs => h _ (path_mem_loop γ hs)),
    pathIntegral_congr (fun s hs => h _ (reflectedPath_mem_loop γ hs))]

theorem pathIntegral_finsetSum {ι : Type*} (s : Finset ι) {γ : ℝ → ℂ} {Λ : ℝ≥0}
    (hγ : LipschitzWith Λ γ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (fun t => f i (γ t)) (Icc (0:ℝ) 1)) :
    pathIntegral γ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, pathIntegral γ (f i) := by
  classical
  simp only [pathIntegral, Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum (fun i hi => pathIntegral_integrable hγ (hf i hi))

theorem contourIntegral_finsetSum {ι : Type*} (s : Finset ι) {γ : ℝ → ℂ} {Λ : ℝ≥0}
    (hγ : LipschitzWith Λ γ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (loop γ)) :
    contourIntegral γ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, contourIntegral γ (f i) := by
  classical
  unfold contourIntegral
  rw [pathIntegral_finsetSum s hγ f (fun i hi => (hf i hi).comp hγ.continuous.continuousOn
    (fun t ht => path_mem_loop γ ht))]
  rw [pathIntegral_finsetSum s (reflectedPath_lipschitz hγ) f (fun i hi =>
    (hf i hi).comp (reflectedPath_lipschitz hγ).continuous.continuousOn
      (fun t ht => reflectedPath_mem_loop γ ht))]
  rw [Finset.sum_sub_distrib]

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
