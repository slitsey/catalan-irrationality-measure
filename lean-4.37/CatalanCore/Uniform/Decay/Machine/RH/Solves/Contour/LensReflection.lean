module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ReflectionRing
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningReflection
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem lensMatrix_reflection {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ} (hz : 0 < z.im) :
    lensMatrix P D j (star t) (star k) o (star z) =
      reflectionSign*entryConjugate (lensMatrix P D j t k o z)*reflectionSign := by
  have hl : (star z ∈ D.left) = (z ∈ D.left) := propext (hD.symmetric_left z).symm
  have hr : (star z ∈ D.right) = (z ∈ D.right) := propext (hD.symmetric_right z).symm
  have hc : Beta.z₂ (star z)^(2*(Beta.tuple P j o).g)*
      (if star z ∈ D.left then 1 else if star z ∈ D.right then star k else 0) =
      star (Beta.z₂ z^(2*(Beta.tuple P j o).g)*(if z ∈ D.left then 1 else if z ∈ D.right then k else 0)) := by
    rw [z₂_star_nonreal hz.ne',hl,hr]
    split_ifs <;> simp [star_mul,star_zpow₀,mul_comm]
  have hrow (right : Bool) (V : Set ℂ) (hV : V ⊆ {w : ℂ | 0 < w.im}) :
      signedOpening V (rawRowWeight (Beta.tuple P j o) (star t) right (star z)) (star z) =
      star (signedOpening V (rawRowWeight (Beta.tuple P j o) t right z) z) := by
    rw [rawRowWeight_star_nonreal _ _ _ hz.ne']
    exact signedOpening_reflection_neg hV hz _
  have hb : signedOpening D.column ((star z)^(Beta.tuple P j o).b*(1-star z)^(Beta.tuple P j o).q) (star z) =
      -star (signedOpening D.column (z^(Beta.tuple P j o).b*(1-z)^(Beta.tuple P j o).q) z) := by
    change signedOpening D.column (Seams.columnProduct _ (star z)) (star z) = _
    rw [columnProduct_star]
    exact signedOpening_reflection hD.column_upper hz _
  simp only [lensMatrix,entryConjugate_mul,reflectionSign_product,entryConjugate_add,
    entryConjugate_one,entryConjugate_single,reflectionSign_elementary]
  simp only [hc,hrow false D.rowLeft hD.rowLeft_upper,hrow true D.rowRight hD.rowRight_upper,hb,
    star_add,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

