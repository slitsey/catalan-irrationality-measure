module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.PrimitiveDisc
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamDefs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def germOuter {P : Parameters} (C : Curve P) (j : ℕ) (G : Fin 4 → ℂ → ℂ) (z : ℂ) : Mat :=
  diagonal fun a => Complex.exp ((P.n0*j : ℝ)*G a z)*(![1,freePhase C j,1,1] : Fin 4 → ℂ) a

theorem germOuter_unit {P : Parameters} (C : Curve P) (j : ℕ) (G : Fin 4 → ℂ → ℂ) (z : ℂ) :
    IsUnit (germOuter C j G z) := by
  rw [germOuter,Matrix.isUnit_diagonal,Pi.isUnit_iff]
  intro a
  apply IsUnit.mul (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _))
  fin_cases a <;> simp [freePhase,Complex.exp_ne_zero]

theorem germOuter_analyticAt {P : Parameters} (C : Curve P) (j : ℕ) (G : Fin 4 → ℂ → ℂ)
    {z : ℂ} (hG : ∀ a, AnalyticAt ℂ (G a) z) : AnalyticAt ℂ (germOuter C j G) z := by
  apply analyticAt_matrix_of_entries
  intro r a
  by_cases hra : r = a
  · subst a
    simp only [germOuter,Matrix.diagonal_apply_eq]
    exact ((analyticAt_const.mul (hG r)).cexp').mul analyticAt_const
  · simp only [germOuter,Matrix.diagonal_apply_ne _ hra]
    exact analyticAt_const

theorem PrimitiveDisc.upperOuter_match {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (j : ℕ) {z : ℂ} (hz : z ∈ X.domain) (hi : 0 ≤ z.im) :
    germOuter C j X.upperG z = outer C j z := by
  unfold germOuter outer
  congr 1
  funext a
  rw [X.upper_match a z hz hi]

theorem PrimitiveDisc.lowerOuter_match {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (j : ℕ) {z : ℂ} (hz : z ∈ X.domain) (hi : z.im < 0) :
    germOuter C j X.lowerG z = outer C j z := by
  unfold germOuter outer
  congr 1
  funext a
  rw [X.lower_match a z hz hi]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

