module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.RowLift

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

theorem diagonal_row_inverse (d : Fin 4 → ℂ) (hd : IsUnit (Matrix.diagonal d)) (r : Fin 4) :
    d r • ((Pi.single r 1) ᵥ* (Matrix.diagonal d)⁻¹) = Pi.single r 1 := by
  ext a
  have h := congrArg (fun M : Mat => M r a)
    (Matrix.mul_nonsing_inv (Matrix.diagonal d) ((Matrix.isUnit_iff_isUnit_det _).mp hd))
  simpa [Matrix.diagonal_mul, Matrix.single_one_vecMul, Matrix.row, Pi.smul_apply,
    smul_eq_mul, Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-- A physical matrix solution has an identity-normalized lift to the exact transition system. -/
theorem Charts.matrix_lift {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {n : ℕ} (hn : ∀ i, (X.chart i).start ≤ n)
    {t k : ℂ} (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ Real.exp (-δ * n)) (o : Offset P)
    {Y : ℂ → Mat} (hY : Beta.IsSol (Beta.tuple P n o) t k Y)
    (Q : Transition X.cover 4)
    (hQ : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      Q.Q i j z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹) :
    ∃ H : Fin X.count → ℂ → Mat,
      (∀ r, Q.IsRow (Pi.single r 1) fun i z => H i z r) ∧
      ∀ i, ∀ z ∈ X.cover.U i, z.im ≠ 0 →
        H i z = outerConstant C n * Y z * ((X.chart i).F n t k o z)⁻¹ := by
  classical
  have hex := fun r => X.row_lift hn ht hk o (hY r) Q hQ
  choose h hh he using hex
  let d : Fin 4 → ℂ := fun r => (outerConstant C n) r r
  have hd : Matrix.diagonal d = outerConstant C n := by
    simp [d, outerConstant]
  refine ⟨fun i z r => d r • h r i z, ?_, ?_⟩
  · intro r
    have hs := transition_row_smul (hh r) (d r)
    have hc : d r • ((Pi.single r 1) ᵥ* (outerConstant C n)⁻¹) = Pi.single r 1 := by
      rw [← hd]
      exact diagonal_row_inverse d (hd.symm ▸ outerConstant_unit C n) r
    simpa only [hc] using hs
  · intro i z hz him
    ext r a
    dsimp only
    rw [he r i z hz him]
    rw [← hd, Matrix.mul_assoc, Matrix.diagonal_mul]
    rfl
end Solves
end CatalanCore.Uniform.Decay.Machine.RH


