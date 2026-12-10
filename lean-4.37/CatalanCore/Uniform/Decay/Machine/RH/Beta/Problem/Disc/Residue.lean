module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Moments
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.ResiduePrimitive
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Reflection

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory
open scoped NNReal

theorem root_im_eq_zero {z : ℂ} (hz : z ∈ rootDomain) (hi : z.im = 0) : (root z).im = 0 := by
  have he : starRingEnd ℂ z = z := by apply Complex.ext <;> simp [hi]
  have h := congrArg Complex.im (root_conj hz)
  rw [he] at h
  simp only [Complex.conj_im] at h
  linarith

theorem log_one_add_root_im_eq_zero {z : ℂ} (hz : z ∈ rootDomain) (hi : z.im = 0) :
    (Complex.log (1+root z)).im = 0 := by
  rw [Complex.log_im,Complex.arg_eq_zero_iff]
  constructor
  · change 0 ≤ 1+(root z).re; linarith [root_re_pos hz]
  · simpa using root_im_eq_zero hz hi

theorem monomial_residue {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (hmap : MapsTo γ (Icc (0:ℝ) 1) upperDomain)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re)
    (h1 : (γ 1).im = 0 ∧ (γ 1).re < 0) :
    contourIntegral γ (monomial (-1)) = 2*Real.pi*Complex.I := by
  have hmn : MapsTo γ (Icc (0:ℝ) 1) (rootDomain \ {0}) := by
    intro s hs
    refine ⟨(hmap hs).1, ?_⟩
    have hn := Complex.slitPlane_ne_zero (hmap hs).2
    simp only [Set.mem_singleton_iff]
    intro h
    simp [h] at hn
  have hc := (monomial_continuousOn (-1)).comp hγ.continuous.continuousOn hmn
  have hd : ∀ z ∈ upperDomain, HasDerivAt residuePrimitive (monomial (-1) z) z := by
    intro z hz
    convert residuePrimitive_hasDerivAt hz using 1
    simp [monomial,zpow_neg_one,div_eq_mul_inv,mul_comm]
  have hi := pathIntegral_eq_sub hγ upperDomain_open hmap hd
    ((monomial_continuousOn (-1)).mono (fun z hz => by
      refine ⟨hz.1, ?_⟩
      have hn := Complex.slitPlane_ne_zero hz.2
      simp only [Set.mem_singleton_iff]
      intro h; simp [h] at hn))
  have he0 : ((γ 0).re : ℂ) = γ 0 := by apply Complex.ext <;> simp [h0.1]
  have he1 : ((γ 1).re : ℂ) = γ 1 := by apply Complex.ext <;> simp [h1.1]
  have hu0 := upperLog_of_real_pos h0.2
  have hu1 := upperLog_of_real_neg h1.2
  rw [he0] at hu0
  rw [he1] at hu1
  have him : (pathIntegral γ (monomial (-1))).im = Real.pi := by
    rw [hi]
    simp only [residuePrimitive,Complex.sub_im,hu0,hu1,
      log_one_add_root_im_eq_zero (hmap (by constructor <;> norm_num)).1 h0.1,
      log_one_add_root_im_eq_zero (hmap (by constructor <;> norm_num)).1 h1.1]
    simp
  have hr := pathIntegral_reflected hγ hc (fun s hs => by
    dsimp [monomial]
    rw [root_conj (hmn hs).1]
    simp only [map_div₀,map_zpow₀])
  rw [contourIntegral,hr]
  apply Complex.ext <;> simp [him] <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
