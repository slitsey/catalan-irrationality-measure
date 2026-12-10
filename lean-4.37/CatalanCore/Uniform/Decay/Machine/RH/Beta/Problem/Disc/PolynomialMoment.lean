module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.AllMoments

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory OAI.InternalCatalan Polynomial
open scoped NNReal

theorem loop_subset_rootDomain_nonzero {γ : ℝ → ℂ}
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im) : loop γ ⊆ rootDomain \ {0} := by
  have hu := path_maps_upperDomain h0 h1 hi
  have hm : ∀ s ∈ Icc (0:ℝ) 1, γ s ∈ rootDomain \ {0} := by
    intro s hs
    refine ⟨(hu hs).1, ?_⟩
    have hn := Complex.slitPlane_ne_zero (hu hs).2
    simp only [Set.mem_singleton_iff]
    intro h; simp [h] at hn
  rintro z (⟨s,hs,rfl⟩ | ⟨z,⟨s,hs,rfl⟩,rfl⟩)
  · exact hm s hs
  · refine ⟨rootDomain_conj (hm s hs).1, ?_⟩
    simpa using (hm s hs).2

theorem contour_polynomial {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im)
    (F : ℤ[X]) (H : ℕ) (hF : F.natDegree < H) (a : ℤ) :
    contourIntegral γ (fun z => F.eval₂ (Int.castRingHom ℂ) z⁻¹ * z^(a-1) / root z) =
      (2*Real.pi*Complex.I) * ∑ i ∈ Finset.range H,
        (F.coeff i:ℂ)*(centralCoeffKernel ((i:ℤ)-a):ℂ) := by
  have hm := loop_subset_rootDomain_nonzero h0 h1 hi
  have he : contourIntegral γ (fun z => F.eval₂ (Int.castRingHom ℂ) z⁻¹ * z^(a-1) / root z) =
      contourIntegral γ (fun z => ∑ i ∈ Finset.range H, (F.coeff i:ℂ)*monomial (a-1-(i:ℤ)) z) := by
    apply contourIntegral_congr
    intro z hz
    have hn : z ≠ 0 := by simpa using (hm hz).2
    rw [Polynomial.eval₂_eq_sum_range' _ hF]
    simp only [Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hp : (z⁻¹)^i * z^(a-1) = z^(a-1-(i:ℤ)) := by
      calc
        _ = z^(a-1) / z^(i:ℤ) := by simp only [zpow_natCast,div_eq_mul_inv,inv_pow]; ring
        _ = _ := (zpow_sub₀ hn _ _).symm
    dsimp [monomial]
    rw [← hp]
    ring
  rw [he,contourIntegral_finsetSum (Finset.range H) hγ
    (fun (i:ℕ) (z:ℂ) => (F.coeff i:ℂ)*monomial (a-1-(i:ℤ)) z) (fun i _ =>
    ((monomial_continuousOn (a-1-(i:ℤ))).mono hm).const_mul _)]
  simp_rw [contourIntegral_const_mul,contour_monomial hγ h0 h1 hi]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show -(a-1-(i:ℤ))-1 = (i:ℤ)-a by ring]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
