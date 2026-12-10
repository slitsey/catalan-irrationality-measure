module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.RawMoment

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory OAI.InternalCatalan Polynomial CatalanMeasure.Parametric
open scoped NNReal

theorem rawIntegrand_continuousOn (F : ℤ[X]) (a : ℤ) :
    ContinuousOn (fun z : ℂ => F.eval₂ (Int.castRingHom ℂ) z⁻¹ * z^(a-1)/root z)
      (rootDomain \ {0}) := by
  have hn : ∀ z ∈ rootDomain \ {0}, z ≠ 0 := fun z hz => by simpa using hz.2
  have hf := (F.continuous_eval₂ (Int.castRingHom ℂ)).continuousOn.comp
    (continuousOn_id.inv₀ hn) (fun _ _ => Set.mem_univ _)
  exact (hf.mul (continuousOn_id.zpow₀ (a-1) (fun z hz => Or.inl (hn z hz)))).div
    (root_continuousOn.mono (fun _ hz => hz.1)) (fun _ hz => root_ne_zero hz.1)

theorem filteredCatalan_contour {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j)
    {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im) (r c : ℕ) :
    (2*Real.pi*Complex.I)*(filteredCatalanCoeffRat P j r c:ℂ) =
      4*contourIntegral γ (fun z => (rowP P j r).eval₂ (Int.castRingHom ℂ) z⁻¹ *
        z^(((P.b j+c:ℕ):ℤ)-1)*(1-z)^(P.q j)/root z) := by
  let F := rowP P j r
  let a := P.b j+c
  let f (v : ℕ) (z : ℂ) := (filterCoeffRat P j v:ℂ) *
    (F.eval₂ (Int.castRingHom ℂ) z⁻¹*z^(((a+v:ℕ):ℤ)-1)/root z)
  have hm := loop_subset_rootDomain_nonzero h0 h1 hi
  have hf (v : ℕ) : ContinuousOn (f v) (loop γ) :=
    ((rawIntegrand_continuousOn F (a+v)).mono hm).const_mul _
  have he : contourIntegral γ (fun z => ∑ v ∈ Finset.range (P.q j+1),f v z) =
      contourIntegral γ (fun z => F.eval₂ (Int.castRingHom ℂ) z⁻¹ *
        z^((a:ℤ)-1)*(1-z)^(P.q j)/root z) := by
    apply contourIntegral_congr
    intro z hz
    have hn : z ≠ 0 := by simpa using (hm hz).2
    have hp (v : ℕ) : z^(((a+v:ℕ):ℤ)-1) = z^((a:ℤ)-1)*z^v := by
      rw [show ((a+v:ℕ):ℤ)-1 = ((a:ℤ)-1)+(v:ℤ) by omega,zpow_add₀ hn,zpow_natCast]
    dsimp only [f]
    simp_rw [hp]
    unfold CatalanMeasure.Parametric.filterCoeffRat
    push_cast
    rw [← binomial_neg z (P.q j),Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [contourIntegral_finsetSum _ hγ f (fun v _ => hf v)] at he
  unfold CatalanMeasure.Parametric.filteredCatalanCoeffRat
  push_cast
  rw [Finset.mul_sum]
  calc
    _ = 4 * ∑ v ∈ Finset.range (P.q j+1),contourIntegral γ (f v) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [f,F,a]
      rw [contourIntegral_const_mul]
      have hh := rawCatalan_contour hP hj hγ h0 h1 hi r (P.b j+c+v)
      linear_combination -(filterCoeffRat P j v:ℂ)*hh
    _ = _ := congrArg (fun z : ℂ => 4*z) he

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
