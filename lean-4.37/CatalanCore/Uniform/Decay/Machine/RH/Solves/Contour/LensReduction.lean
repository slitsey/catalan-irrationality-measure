module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawJump
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RealRoots
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
attribute [local instance] Classical.propDecidable

theorem lensSide_offband (P : Parameters) (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (I : Fin 9) (h1 : I ≠ 1) (h4 : I ≠ 4) (h7 : I ≠ 7)
    (upper : Bool) (x : ℝ) :
    lensSide P D j t k o I upper x = 1 + single 1 0
      ((if upper then Beta.z₂ x else star (Beta.z₂ x)) ^ (2*(Beta.tuple P j o).g) *
        (if (x : ℂ) ∈ D.left then 1 else if (x : ℂ) ∈ D.right then k else 0)) := by
  simp [lensSide,h1,h4,h7]

/-- On an exterior gap the only two raw errors lie in the last column of the row block. -/
theorem exterior_core {P : Parameters} (D : Lenses) (j : ℕ) (t k : ℂ)
    (o : Offset P) (I : Fin 9) (h1 : I ≠ 1) (h4 : I ≠ 4) (h7 : I ≠ 7)
    (x : ℝ) (hx : x < -1 ∨ 1 < x) (a b : ℂ)
    (hJ : Beta.jump (Beta.tuple P j o) t k x x = 1 + single 0 2 a + single 1 2 b) :
    (lensSide P D j t k o I false x)⁻¹ * Beta.jump (Beta.tuple P j o) t k x x *
      lensSide P D j t k o I true x =
      1 + single 0 2 a + single 1 2
        (b - (Beta.z₂ x ^ (2*(Beta.tuple P j o).g) *
          (if (x : ℂ) ∈ D.left then 1 else if (x : ℂ) ∈ D.right then k else 0))*a) := by
  have hq : star (Beta.z₂ (x : ℂ)) = Beta.z₂ x := by
    rw [z₂_real_exterior hx]
    simp
  rw [lensSide_offband P D j t k o I h1 h4 h7 false x,
    lensSide_offband P D j t k o I h1 h4 h7 true x]
  simp only [Bool.false_eq_true,ite_false,ite_true,hq]
  rw [elementary_inverse 1 0 (by norm_num),hJ]
  exact exterior_first_lens _ _ _

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
