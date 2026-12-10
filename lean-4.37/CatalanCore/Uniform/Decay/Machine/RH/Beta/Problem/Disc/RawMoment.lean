module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.PolynomialMoment
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.RowPolynomial
public import CatalanMeasure.Parametric.CoefficientBounds

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory OAI.InternalCatalan Polynomial CatalanMeasure.Parametric
open scoped NNReal

theorem binomial_neg (z : ℂ) (q : ℕ) :
    ∑ v ∈ Finset.range (q+1), (-1:ℂ)^v*(q.choose v:ℂ)*z^v = (1-z)^q := by
  have h := add_pow (-z) (1:ℂ) q
  rw [show -z+1 = 1-z by ring] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro v _
  rw [show -z = (-1:ℂ)*z by ring,mul_pow,one_pow,mul_one]
  ring

theorem rawCatalan_contour {P : Parameters} (hP : Admissible P) {j : ℕ} (hj : 0 < j)
    {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (γ s).im) (r a : ℕ) :
    4*contourIntegral γ (fun z => (rowP P j r).eval₂ (Int.castRingHom ℂ) z⁻¹ *
      z^((a:ℤ)-1)/root z) = (2*Real.pi*Complex.I)*(rawCatalanCoeffRat P j r a:ℂ) := by
  have hdeg : (rowP P j r).natDegree < P.H j := by
    have hd := rowP_natDegree_le hP hj r
    have hp := C_pos hP hj
    unfold Parameters.H
    unfold Parameters.H at hd
    omega
  rw [contour_polynomial hγ h0 h1 hi _ _ hdeg]
  unfold CatalanMeasure.Parametric.rawCatalanCoeffRat
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
