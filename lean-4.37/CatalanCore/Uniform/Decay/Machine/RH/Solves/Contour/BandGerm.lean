module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealIdentity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExactRows
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExactColumn
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Monomial
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem germJump_real {P : Parameters} {C : Curve P} {I : Fin 9} {x : ℝ}
    (X : PrimitiveDisc C I x) (D : Lenses) (ρ : ℂ → ℂ) (j : ℕ) (t k : ℂ) (o : Offset P)
    {y : ℝ} (hy : (y : ℂ) ∈ X.domain)
    (hρ : ρ k = if (y : ℂ) ∈ D.left then 1 else if (y : ℂ) ∈ D.right then k else 0)
    (hJ : Beta.jump (Beta.tuple P j o) t k x y = Beta.jump (Beta.tuple P j o) t k y y) :
    germJump C I x X.upperG X.lowerG ρ X.root X.lowerRoot j t k o y = Seams.jump C D j t k o I y := by
  have hyI : y ∈ C.interval I := by simpa using X.real_interval y hy
  have hrow : I = 1 ∨ I = 7 → star (Beta.sq y) = Beta.sq y := by
    intro hI
    apply sq_star_real_exterior
    rcases hI with rfl | rfl
    · exact Or.inl hyI.2
    · exact Or.inr (lt_trans C.order.2.2.2.2.2.2.1 hyI.1)
  have hL := germLens_real P D I ρ X.root true j t k o y (by simpa using X.root_match y hy (by simp)) hρ hrow
  have hR := germLens_real P D I ρ X.lowerRoot false j t k o y (by simpa using X.lowerRoot_real hy) hρ hrow
  unfold germJump Seams.jump
  rw [X.lowerOuter_real j hy,X.upperOuter_real j hy,hL,hR,hJ]

theorem band_germ_eq {P : Parameters} (hP : Admissible P) (C : Curve P) {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) {I : Fin 9} (hI : I = 1 ∨ I = 4 ∨ I = 7) {x : ℝ}
    (X : PrimitiveDisc C I x) (ρ : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hxU : (x : ℂ) ∈ U) (hUX : U ⊆ X.domain) (j : ℕ) (t k : ℂ) (o : Offset P) (ht : ‖t‖ = 1)
    (hρ : ∀ y : ℝ, (y : ℂ) ∈ U → ρ k = if (y : ℂ) ∈ D.left then 1 else if (y : ℂ) ∈ D.right then k else 0)
    (hJ : ∀ y : ℝ, (y : ℂ) ∈ U → Beta.jump (Beta.tuple P j o) t k x y = Beta.jump (Beta.tuple P j o) t k y y)
    (hA : AnalyticOnNhd ℂ (germJump C I x X.upperG X.lowerG ρ X.root X.lowerRoot j t k o) U)
    (hM : AnalyticOnNhd ℂ (monomial (weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I) U) :
    Set.EqOn (germJump C I x X.upperG X.lowerG ρ X.root X.lowerRoot j t k o)
      (monomial (weights P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ (gapPhase C j) t) I) U := by
  apply analytic_matrix_eqOn_of_real hU hUc hxU hA hM
  intro y hy
  rw [germJump_real X D ρ j t k o (hUX hy) (hρ y hy) (hJ y hy)]
  have hyI : y ∈ C.interval I := by simpa using X.real_interval y (hUX hy)
  change Seams.jump C D j t k o I y = Seams.model P C j t o I y
  rcases hI with rfl | rfl | rfl
  · exact Seams.left_band_jump_eq hP C D hD j t k ht o hyI
  · exact Seams.column_band_jump_eq hP C D hD j t k o hyI
  · exact Seams.right_band_jump_eq hP C D hD j t k ht o hyI

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

