module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.PathPrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Root

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex
open scoped NNReal

theorem contourIntegral_eq_zero_of_primitive {γ : ℝ → ℂ} {Λ : ℝ≥0}
    (hγ : LipschitzWith Λ γ) {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hmap : MapsTo γ (Icc (0:ℝ) 1) U)
    (hmap' : MapsTo (reflectedPath γ) (Icc (0:ℝ) 1) U)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0)
    (hd : ∀ z ∈ U, HasDerivAt F (G z) z) (hc : ContinuousOn G U) :
    contourIntegral γ G = 0 := by
  have he0 : reflectedPath γ 0 = γ 0 := by
    apply Complex.ext <;> simp [reflectedPath,h0]
  have he1 : reflectedPath γ 1 = γ 1 := by
    apply Complex.ext <;> simp [reflectedPath,h1]
  rw [contourIntegral, pathIntegral_eq_sub hγ hU hmap hd hc,
    pathIntegral_eq_sub (reflectedPath_lipschitz hγ) hU hmap' hd hc, he0, he1, sub_self]

theorem mem_rootDomain_of_real {z : ℂ} (hi : z.im = 0)
    (hl : -1 < z.re) (hu : z.re < 1) : z ∈ rootDomain := by
  left
  change 0 < (1-z^2).re
  simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re,hi]
  nlinarith

theorem path_maps_rootDomain {γ : ℝ → ℂ}
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im) :
    MapsTo γ (Icc (0:ℝ) 1) rootDomain := by
  intro s hs
  by_cases hs0 : s = 0
  · subst s; exact mem_rootDomain_of_real h0.1 (by linarith [h0.2.1]) h0.2.2
  by_cases hs1 : s = 1
  · subst s; exact mem_rootDomain_of_real h1.1 h1.2.1 (by linarith [h1.2.2])
  exact mem_rootDomain_of_nonreal (ne_of_gt (hi s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩))

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
