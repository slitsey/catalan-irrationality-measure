module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Monomial
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Linear
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.ZeroPrimitive

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory
open scoped NNReal

theorem contourIntegral_sub {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (loop γ)) (hg : ContinuousOn g (loop γ)) :
    contourIntegral γ (fun z => f z - g z) = contourIntegral γ f - contourIntegral γ g := by
  have hpath (δ : ℝ → ℂ) (hδ : LipschitzWith Λ δ) (hm : MapsTo δ (Icc (0:ℝ) 1) (loop γ)) :
      pathIntegral δ (fun z => f z - g z) = pathIntegral δ f - pathIntegral δ g := by
    simp only [pathIntegral,sub_mul]
    exact intervalIntegral.integral_sub
      (pathIntegral_integrable hδ (hf.comp hδ.continuous.continuousOn hm))
      (pathIntegral_integrable hδ (hg.comp hδ.continuous.continuousOn hm))
  unfold contourIntegral
  rw [hpath γ hγ (fun _ hs => path_mem_loop γ hs),
    hpath (reflectedPath γ) (reflectedPath_lipschitz hγ) (fun _ hs => reflectedPath_mem_loop γ hs)]
  ring

theorem monomial_recurrence {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (hmap : MapsTo γ (Icc (0:ℝ) 1) (rootDomain \ {0}))
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) (k : ℤ) :
    ((k+1:ℤ):ℂ)*contourIntegral γ (monomial k) =
      ((k+2:ℤ):ℂ)*contourIntegral γ (monomial (k+2)) := by
  have hmap' : MapsTo (reflectedPath γ) (Icc (0:ℝ) 1) (rootDomain \ {0}) := by
    intro s hs
    refine ⟨rootDomain_conj (hmap hs).1, ?_⟩
    simpa [reflectedPath] using (hmap hs).2
  have hm : loop γ ⊆ rootDomain \ {0} := by
    rintro z (⟨s,hs,rfl⟩ | ⟨z,⟨s,hs,rfl⟩,rfl⟩)
    · exact hmap hs
    · exact hmap' hs
  have hc (m : ℤ) := (monomial_continuousOn m).mono hm
  have hz := contourIntegral_eq_zero_of_primitive hγ
    (rootDomain_open.sdiff isClosed_singleton) hmap hmap' h0 h1
    (fun z hz => monomialPrimitive_hasDerivAt k hz.1 (by simpa using hz.2))
    ((((monomial_continuousOn k).const_mul (((k+1:ℤ):ℂ))).sub
      ((monomial_continuousOn (k+2)).const_mul (((k+2:ℤ):ℂ)))))
  rw [contourIntegral_sub hγ ((hc k).const_mul _) ((hc (k+2)).const_mul _),
    contourIntegral_const_mul, contourIntegral_const_mul] at hz
  exact sub_eq_zero.mp hz

theorem monomial_zero {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (hmap : MapsTo γ (Icc (0:ℝ) 1) rootDomain)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) :
    contourIntegral γ (monomial 0) = 0 := by
  have hm : MapsTo (reflectedPath γ) (Icc (0:ℝ) 1) rootDomain :=
    fun s hs => rootDomain_conj (hmap hs)
  have hd : ∀ z ∈ rootDomain, HasDerivAt zeroPrimitive (monomial 0 z) z := by
    intro z hz
    simpa [monomial] using zeroPrimitive_hasDerivAt hz
  exact contourIntegral_eq_zero_of_primitive hγ rootDomain_open hmap hm h0 h1 hd
    (continuousOn_const.div root_continuousOn (fun z hz => root_ne_zero hz))

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
