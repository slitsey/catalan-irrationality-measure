module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermFrame
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def germJump {P : Parameters} (C : Curve P) (I : Fin 9) (x : ℝ)
    (G H : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S T : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  germOuter C j H z*(germLens P I ρ T false j t k o z)⁻¹*
    Beta.jump (Beta.tuple P j o) t k x z*germLens P I ρ S true j t k o z*(germOuter C j G z)⁻¹

theorem germJump_unit {P : Parameters} (C : Curve P) (I : Fin 9) (x : ℝ)
    (G H : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S T : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (germJump C I x G H ρ S T j t k o z) :=
  ((((germOuter_unit C j H z).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr (germLens_unit P I ρ T false j t k o z))).mul
    (SimpleEnd.raw_jump_unit _ t k x z)).mul (germLens_unit P I ρ S true j t k o z)).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr (germOuter_unit C j G z))

theorem germJump_analyticAt {P : Parameters} (C : Curve P) (I : Fin 9) (x : ℝ)
    (G H : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S T : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (ht : t ≠ 0) (hz : z ≠ 0) (h1 : z ≠ 1)
    (hG : ∀ a, AnalyticAt ℂ (G a) z) (hH : ∀ a, AnalyticAt ℂ (H a) z)
    (hS : AnalyticAt ℂ S z) (hT : AnalyticAt ℂ T z) (hS0 : S z ≠ 0) (hT0 : T z ≠ 0)
    (hQS : z+S z ≠ 0) (hQT : z+T z ≠ 0)
    (hJ : AnalyticAt ℂ (Beta.jump (Beta.tuple P j o) t k x) z) :
    AnalyticAt ℂ (germJump C I x G H ρ S T j t k o) z :=
  ((((germOuter_analyticAt C j H hH).mul (analyticAt_matrix_inv
    (germLens_analyticAt P I ρ T false j t k o ht hz h1 hT hT0 hQT)
    (germLens_unit P I ρ T false j t k o z))).mul hJ).mul
    (germLens_analyticAt P I ρ S true j t k o ht hz h1 hS hS0 hQS)).mul
    (analyticAt_matrix_inv (germOuter_analyticAt C j G hG) (germOuter_unit C j G z))

theorem germFrame_upper_normalized {P : Parameters} (C : Curve P) (D : Lenses) (I : Fin 9) (x : ℝ)
    (G : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hi : 0 ≤ z.im)
    (hL : lensMatrix P D j t k o z = germLens P I ρ S true j t k o z)
    (hO : outer C j z = germOuter C j G z) :
    normalizedFrame P C D (germFrame C I x G ρ S) j t k o z = 1 := by
  simp only [normalizedFrame,germFrame,SimpleEnd.rawFrame,hi,ite_true,germUpperFrame,hL,hO]
  have hLi := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (germLens_unit P I ρ S true j t k o z))
  have hOi := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (germOuter_unit C j G z))
  calc
    _ = germOuter C j G z*((germLens P I ρ S true j t k o z)⁻¹*germLens P I ρ S true j t k o z)*(germOuter C j G z)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hLi,Matrix.mul_one,hOi]

theorem germFrame_lower_normalized {P : Parameters} (C : Curve P) (D : Lenses) (I : Fin 9) (x : ℝ)
    (G H : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S T : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hi : z.im < 0)
    (hL : lensMatrix P D j t k o z = germLens P I ρ T false j t k o z)
    (hO : outer C j z = germOuter C j H z) :
    normalizedFrame P C D (germFrame C I x G ρ S) j t k o z =
      (germJump C I x G H ρ S T j t k o z)⁻¹ := by
  simp only [normalizedFrame,germFrame,SimpleEnd.rawFrame,not_le.mpr hi,ite_false,germUpperFrame,hL,hO,
    germJump,Matrix.mul_inv_rev]
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (germOuter_unit C j G z)),
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (germLens_unit P I ρ T false j t k o z))]
  simp only [Matrix.mul_assoc]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
