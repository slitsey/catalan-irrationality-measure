module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CoreBounds
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CompactInverse

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

def placeNorm (_e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) : ℝ := 4

theorem placeNorm_nonneg (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) : 0 ≤ placeNorm e := by norm_num [placeNorm]

theorem place_norm_bound (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2)) (A B : Mat2) :
    ‖place e A B‖ ≤ placeNorm e*(‖A‖+‖B‖) := by
  have hn : ‖place e A B‖₊ ≤ 4*(‖A‖₊+‖B‖₊) := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro r _
    calc
      ∑ a : Fin 4, ‖place e A B r a‖₊ ≤ ∑ _a : Fin 4, (‖A‖₊+‖B‖₊) := by
        apply Finset.sum_le_sum
        intro a _
        change ‖Matrix.fromBlocks A 0 0 B (e r) (e a)‖₊ ≤ _
        cases e r with
        | inl i =>
          cases e a with
          | inl j => exact (Matrix.nnNorm_apply_le_linfty_opNNNorm A i j).trans (le_add_of_nonneg_right (by positivity))
          | inr j => simp [Matrix.fromBlocks]
        | inr i =>
          cases e a with
          | inl j => simp [Matrix.fromBlocks]
          | inr j => exact (Matrix.nnNorm_apply_le_linfty_opNNNorm B i j).trans (le_add_of_nonneg_left (by positivity))
      _ = _ := by simp <;> ring
  change ‖place e A B‖ ≤ 4*(‖A‖+‖B‖)
  exact_mod_cast hn

theorem place_product_bounds (e : Fin 4 ≃ (Fin 2 ⊕ Fin 2))
    {Q U B : Mat2} {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hQu : IsUnit Q) (hUu : IsUnit U) (hBu : IsUnit B)
    (hQ : ‖Q‖ ≤ R) (hQi : ‖Q⁻¹‖ ≤ R)
    (hU : ‖U‖ ≤ S) (hUi : ‖U⁻¹‖ ≤ S) (hB : ‖B‖ ≤ S) (hBi : ‖B⁻¹‖ ≤ S) :
    ‖place e (Q*U) B‖ ≤ placeNorm e*(R*S+S) ∧
      ‖(place e (Q*U) B)⁻¹‖ ≤ placeNorm e*(R*S+S) := by
  have hn : ‖Q*U‖ ≤ R*S := (norm_mul_le _ _).trans (mul_le_mul hQ hU (norm_nonneg _) hR)
  have hi : ‖(Q*U)⁻¹‖ ≤ R*S := by
    rw [Matrix.mul_inv_rev]
    exact (norm_mul_le _ _).trans ((mul_le_mul hUi hQi (norm_nonneg _) hS).trans_eq (mul_comm S R))
  constructor
  · exact (place_norm_bound e _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add hn hB) (placeNorm_nonneg e))
  · rw [place_inverse e (hQu.mul hUu) hBu]
    exact (place_norm_bound e _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add hi hBi) (placeNorm_nonneg e))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

