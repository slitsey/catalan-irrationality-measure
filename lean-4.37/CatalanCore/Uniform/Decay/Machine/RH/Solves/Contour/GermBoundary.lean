module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermJump
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermRoots
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealRoots
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem PrimitiveDisc.upperG_real {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (a : Fin 4) {y : ℝ} (hy : (y : ℂ) ∈ X.domain) :
    X.upperG a y = C.g a y := by
  simpa only [phase,Complex.ofReal_im,le_refl,ite_true] using X.upper_match a y hy (by simp)

theorem PrimitiveDisc.lowerG_real {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (a : Fin 4) {y : ℝ} (hy : (y : ℂ) ∈ X.domain) :
    X.lowerG a y = star (C.g a y) := by
  rw [X.reflected_primitives a]
  unfold reflectedScalar
  simp only [show star (y : ℂ) = (y : ℂ) by simp,X.upperG_real a hy]

theorem PrimitiveDisc.upperOuter_real {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (j : ℕ) {y : ℝ} (hy : (y : ℂ) ∈ X.domain) :
    germOuter C j X.upperG y = Seams.outerSide C j true y := by
  unfold germOuter Seams.outerSide
  simp only [Bool.true_eq,ite_true]
  congr 1
  funext a
  rw [X.upperG_real a hy]

theorem PrimitiveDisc.lowerOuter_real {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (j : ℕ) {y : ℝ} (hy : (y : ℂ) ∈ X.domain) :
    germOuter C j X.lowerG y = Seams.outerSide C j false y := by
  unfold germOuter Seams.outerSide
  simp only [Bool.false_eq_true,ite_false]
  congr 1
  funext a
  rw [X.lowerG_real a hy]

theorem sq_star_real_exterior {y : ℝ} (hy : y < -1 ∨ 1 < y) : star (Beta.sq y) = Beta.sq y := by
  apply Complex.ext <;> simp [Complex.star_def,Seams.sq_im_eq_zero_exterior hy]

theorem germLens_real (P : Parameters) (D : Lenses) (I : Fin 9) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (upper : Bool) (j : ℕ) (t k : ℂ) (o : Offset P) (y : ℝ)
    (hS : S y = if upper then Beta.sq y else star (Beta.sq y))
    (hρ : ρ k = if (y : ℂ) ∈ D.left then 1 else if (y : ℂ) ∈ D.right then k else 0)
    (hrow : I = 1 ∨ I = 7 → star (Beta.sq y) = Beta.sq y) :
    germLens P I ρ S upper j t k o y = Seams.lensSide P D j t k o I upper y := by
  have hq : (y : ℂ)+star (Beta.sq y) = star (Beta.z₂ y) := by simp [Beta.z₂]
  cases upper <;> by_cases hI1 : I = 1 <;> by_cases hI7 : I = 7
  all_goals first
    | (have hs := hrow (Or.inl hI1); simp [germLens,Seams.lensSide,germRawRow,rawRowWeight,Seams.columnProduct,hS,hρ,hI1,hI7,hs,Beta.z₂,hq])
    | (have hs := hrow (Or.inr hI7); simp [germLens,Seams.lensSide,germRawRow,rawRowWeight,Seams.columnProduct,hS,hρ,hI1,hI7,hs,Beta.z₂,hq])
    | simp [germLens,Seams.lensSide,germRawRow,rawRowWeight,Seams.columnProduct,hS,hρ,hI1,hI7,hq,Beta.z₂]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

