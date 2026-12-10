module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Weighted
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Linear

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Complex MeasureTheory Matrix Polynomial
open scoped NNReal

theorem row_contour_representation {P : CatalanMeasure.Parametric.Parameters} {j : ℕ}
    {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ) {w : ℂ → ℂ}
    (hw : ContinuousOn w (loop γ)) (c₀ : ℂ)
    (hL : ∀ r c : Fin (nominal P j).n, L P j r c = c₀ * contourIntegral γ (fun z =>
      (Chebyshev.T ℂ ((r:ℤ)-(nominal P j).g)).eval z * z^(c:ℕ)*w z))
    (x : Fin (nominal P j).n → ℂ) (c : Fin (nominal P j).n) :
    (x ᵥ* L P j) c = c₀ * contourIntegral γ (fun z => rowFunction (nominal P j) x z*z^(c:ℕ)*w z) := by
  classical
  let f (r : Fin (nominal P j).n) (z : ℂ) := x r *
    ((Chebyshev.T ℂ ((r:ℤ)-(nominal P j).g)).eval z*z^(c:ℕ)*w z)
  have hf (r : Fin (nominal P j).n) : ContinuousOn (f r) (loop γ) := by
    dsimp [f]
    exact (((Polynomial.continuous_aeval _).continuousOn.mul (continuous_id.pow _).continuousOn).mul hw).const_mul _
  calc
    _ = c₀ * ∑ r : Fin (nominal P j).n, contourIntegral γ (f r) := by
      simp only [Matrix.vecMul,dotProduct,hL,Finset.mul_sum,f,contourIntegral_const_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = c₀ * contourIntegral γ (fun z => ∑ r : Fin (nominal P j).n, f r z) := by
      rw [contourIntegral_finsetSum Finset.univ hγ f (fun r _ => hf r)]
    _ = _ := by
      congr 1
      apply contourIntegral_congr
      intro z _
      simp only [f,rowFunction,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring

theorem row_displacement_eq_zero_of_contour {P : CatalanMeasure.Parametric.Parameters} {j : ℕ}
    {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ) {w : ℂ → ℂ}
    (hw : ContinuousOn w (loop γ)) (c₀ : ℂ)
    (hL : ∀ r c : Fin (nominal P j).n, L P j r c = c₀ * contourIntegral γ (fun z =>
      (Chebyshev.T ℂ ((r:ℤ)-(nominal P j).g)).eval z * z^(c:ℕ)*w z))
    (x : Fin (nominal P j).n → ℂ)
    (hx : ∀ z ∈ loop γ, rowFunction (nominal P j) x z = 0) : x ᵥ* L P j = 0 := by
  ext c
  rw [row_contour_representation hγ hw c₀ hL]
  have he : contourIntegral γ (fun z => rowFunction (nominal P j) x z*z^(c:ℕ)*w z) =
      contourIntegral γ (fun _ => 0) := by
    apply contourIntegral_congr
    intro z hz
    rw [hx z hz,zero_mul,zero_mul]
  rw [he]
  simp [contourIntegral,pathIntegral]

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
