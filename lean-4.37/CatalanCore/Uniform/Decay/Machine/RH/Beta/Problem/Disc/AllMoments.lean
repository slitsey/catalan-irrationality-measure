module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Residue
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Central

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory OAI.InternalCatalan
open scoped NNReal

theorem monomial_one {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (hmap : MapsTo γ (Icc (0:ℝ) 1) rootDomain)
    (h0 : (γ 0).im = 0) (h1 : (γ 1).im = 0) :
    contourIntegral γ (monomial 1) = 0 := by
  have hm : MapsTo (reflectedPath γ) (Icc (0:ℝ) 1) rootDomain :=
    fun s hs => rootDomain_conj (hmap hs)
  have hd : ∀ z ∈ rootDomain, HasDerivAt (fun z => -root z) (monomial 1 z) z := by
    intro z hz
    convert (root_hasDerivAt hz).neg using 1
    dsimp [monomial]
    simp only [zpow_one,neg_div,neg_neg]
  exact contourIntegral_eq_zero_of_primitive hγ rootDomain_open hmap hm h0 h1 hd
    (by
      convert (continuousOn_id.div root_continuousOn (fun z hz => root_ne_zero hz)) using 1
      funext z
      simp only [monomial,zpow_one,Pi.div_apply,id_eq])

theorem path_maps_upperDomain {γ : ℝ → ℂ}
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im) :
    MapsTo γ (Icc (0:ℝ) 1) upperDomain := by
  intro s hs
  refine ⟨path_maps_rootDomain h0 h1 hi hs, ?_⟩
  change 0 < (-Complex.I*γ s).re ∨ (-Complex.I*γ s).im ≠ 0
  by_cases hs0 : s = 0
  · subst s
    right
    simpa using ne_of_gt h0.2.1
  by_cases hs1 : s = 1
  · subst s
    right
    simpa using ne_of_lt h1.2.2
  left
  simpa using hi s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),lt_of_le_of_ne hs.2 hs1⟩

theorem contour_monomial {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im) (k : ℤ) :
    contourIntegral γ (monomial k) = (2*Real.pi*Complex.I)*(centralCoeffKernel (-k-1):ℂ) := by
  let J : ℤ → ℂ := fun m => contourIntegral γ (monomial m)
  have hu := path_maps_upperDomain h0 h1 hi
  have hm := path_maps_rootDomain h0 h1 hi
  have hn : MapsTo γ (Icc (0:ℝ) 1) (rootDomain \ {0}) := by
    intro s hs
    refine ⟨hm hs, ?_⟩
    have hz := Complex.slitPlane_ne_zero (hu hs).2
    simp only [Set.mem_singleton_iff]
    intro he; simp [he] at hz
  have hrec := monomial_recurrence hγ hn h0.1 h1.1
  have hz := monomial_zero hγ hm h0.1 h1.1
  have hone := monomial_one hγ hm h0.1 h1.1
  have hres := monomial_residue hγ hu ⟨h0.1,h0.2.1⟩ ⟨h1.1,h1.2.2⟩
  by_cases hk : 0 ≤ k
  · have he : (k.toNat:ℤ) = k := Int.toNat_of_nonneg hk
    have hh := moments_nonnegative_zero J hz hone hrec k.toNat
    rw [he] at hh
    rw [centralCoeffKernel_of_neg (by omega : -k-1 < 0),Rat.cast_zero,mul_zero]
    exact hh
  · let n := (-k-1).toNat
    have he : (n:ℤ) = -k-1 := Int.toNat_of_nonneg (by omega)
    have he' : -(n:ℤ)-1 = k := by omega
    have hh := moments_negative J (2*Real.pi*Complex.I) hz hres hrec n
    rw [he',he] at hh
    exact hh

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
