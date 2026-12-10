module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.FilteredMoment
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.RowDensity

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex CatalanMeasure.Parametric Polynomial
open scoped NNReal

noncomputable def contourFactor (P : Parameters) (j : ℕ) : ℂ :=
  4*(-1:ℂ)^(P.h j)/(2*Real.pi*Complex.I)

theorem contourFactor_norm_le_one (P : Parameters) (j : ℕ) : ‖contourFactor P j‖ ≤ 1 := by
  have hp := Real.pi_gt_three
  have hn : ‖contourFactor P j‖ = 4/(2*Real.pi) := by
    simp [contourFactor,norm_div,norm_mul,norm_pow,abs_of_pos Real.pi_pos]
  rw [hn]
  apply (div_le_one (by positivity)).mpr
  linarith

theorem displacement_contour {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j)
    {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im) (r c : Fin (nominal P j).n) :
    L P j r c = contourFactor P j * contourIntegral γ (fun z =>
      (Chebyshev.T ℂ ((r:ℤ)-(nominal P j).g)).eval z*z^(c:ℕ)*density (nominal P j) z) := by
  have hm := loop_subset_rootDomain_nonzero h0 h1 hi
  have he : contourIntegral γ (fun z => (rowP P j r).eval₂ (Int.castRingHom ℂ) z⁻¹ *
        z^(((P.b j+(c:ℕ):ℕ):ℤ)-1)*(1-z)^(P.q j)/root z) =
      (-1:ℂ)^(P.h j)*contourIntegral γ (fun z =>
        (Chebyshev.T ℂ ((r:ℤ)-(nominal P j).g)).eval z*z^(c:ℕ)*density (nominal P j) z) := by
    rw [← contourIntegral_const_mul]
    apply contourIntegral_congr
    intro z hz
    simpa only [nominal,mul_assoc] using row_density_identity hP hj r.isLt (c:ℕ)
      (show z ≠ 0 by simpa using (hm hz).2)
  have hh := filteredCatalan_contour hP hj hγ h0 h1 hi (r:ℕ) (c:ℕ)
  rw [he] at hh
  change (filteredCatalanCoeffRat P j r c:ℂ) = _
  unfold contourFactor
  have hn : (2*Real.pi*Complex.I:ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hn).mpr
  linear_combination hh

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
