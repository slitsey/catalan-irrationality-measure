module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.RowMoment

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory Matrix Polynomial
open scoped NNReal

noncomputable def columnFunction (p : Tuple) (t k η : ℂ) (c : Fin p.n) : ℂ :=
  ∑ r : Fin p.n, (A p t k)⁻¹ c r * (Chebyshev.T ℂ ((r:ℤ)-p.g)).eval η

theorem kernel_eq_sum_columns (p : Tuple) (t k ξ η : ℂ) :
    kernel p t k ξ η = ∑ c : Fin p.n, ξ^(c:ℕ)*columnFunction p t k η c := by
  classical
  simp only [kernel,columnFunction,Finset.mul_sum,mul_assoc]

theorem rowFunction_reconstruct {p : Tuple} {t k : ℂ} (hD : D p t k ≠ 0)
    (x : Fin p.n → ℂ) (η : ℂ) :
    rowFunction p x η = ∑ c : Fin p.n, (x ᵥ* A p t k) c * columnFunction p t k η c := by
  classical
  have hx : (x ᵥ* A p t k) ᵥ* (A p t k)⁻¹ = x := by
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD),Matrix.vecMul_one]
  calc
    _ = rowFunction p ((x ᵥ* A p t k) ᵥ* (A p t k)⁻¹) η := by rw [hx]
    _ = _ := by
      simp only [rowFunction,columnFunction,Matrix.vecMul,dotProduct,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem row_contour_fixedpoint {P : CatalanMeasure.Parametric.Parameters} {j : ℕ} {t k d : ℂ}
    (hD : D (nominal P j) t k ≠ 0)
    {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ) {w : ℂ → ℂ}
    (hw : ContinuousOn w (loop γ)) (c₀ : ℂ)
    (hL : ∀ r c : Fin (nominal P j).n, L P j r c = c₀ * contourIntegral γ (fun z =>
      (Chebyshev.T ℂ ((r:ℤ)-(nominal P j).g)).eval z * z^(c:ℕ)*w z))
    (x : Fin (nominal P j).n → ℂ)
    (hx : x ᵥ* (A (nominal P j) t k+d • L P j) = 0) (η : ℂ) :
    rowFunction (nominal P j) x η = (-d*c₀)*contourIntegral γ (fun ξ =>
      rowFunction (nominal P j) x ξ*kernel (nominal P j) t k ξ η*w ξ) := by
  classical
  let p := nominal P j
  let u := rowFunction p x
  let f (c : Fin p.n) (ξ : ℂ) := columnFunction p t k η c * (u ξ*ξ^(c:ℕ)*w ξ)
  have hf (c : Fin p.n) : ContinuousOn (f c) (loop γ) :=
    (((continuous_rowFunction p x).continuousOn.mul (continuous_id.pow _).continuousOn).mul hw).const_mul _
  have hp := row_pairing_of_perturbed_zero hx
  calc
    _ = ∑ c : Fin p.n, (x ᵥ* A p t k) c * columnFunction p t k η c :=
      rowFunction_reconstruct hD x η
    _ = (-d*c₀)*∑ c : Fin p.n, contourIntegral γ (f c) := by
      rw [hp]
      simp only [Pi.smul_apply,smul_eq_mul, row_contour_representation hγ hw c₀ hL,
        f,contourIntegral_const_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = (-d*c₀)*contourIntegral γ (fun ξ => ∑ c : Fin p.n, f c ξ) := by
      rw [contourIntegral_finsetSum Finset.univ hγ f (fun c _ => hf c)]
    _ = _ := by
      congr 1
      apply contourIntegral_congr
      intro ξ _
      rw [kernel_eq_sum_columns]
      simp only [Finset.mul_sum,Finset.sum_mul,f,u,p]
      apply Finset.sum_congr rfl
      intro c _
      ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
