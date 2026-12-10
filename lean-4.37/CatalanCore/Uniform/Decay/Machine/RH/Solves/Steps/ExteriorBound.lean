module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Pointwise
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Algebra
@[expose] public section
set_option autoImplicit false
open Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- Only the physical fourth column enters the exterior estimate. -/
theorem exterior_entry {P : Parameters} (C : Curve P) (D : Lenses) (j : ℕ)
    (t k : ℂ) (o : Offset P) (z : ℂ) (Y : Mat) (r : Fin 4) :
    (outerConstant C j * Y * lensMatrix P D j t k o z * (outer C j z)⁻¹ *
      inftyPowers P o z) r 3 =
      outerConstant C j r r * Y r 3 * (outer C j z 3 3)⁻¹ * z ^ (offset P o).n := by
  have he := (gauge_entries_ne_zero C j z).2
  have hdiag : outer C j z = diagonal (fun a => outer C j z a a) := by
    ext a b
    by_cases hab : a = b
    · subst b; rw [diagonal_apply_eq]
    · simp [outer, diagonal_apply, hab]
  rw [inftyPowers, Matrix.mul_diagonal, hdiag, diagonal_inv _ he, Matrix.mul_diagonal,
    lens_fourth_column, outerConstant, Matrix.diagonal_mul]
  simp

/-- The physical power at infinity consists of the nominal power and a fixed offset. -/
theorem tuple_n_offset (P : Parameters) (j : ℕ) (o : Offset P) :
    (Beta.tuple P j o).n = P.n0 * j + (offset P o).n := by
  rw [tuple_add_offset]
  rfl

/-- Exterior normalized matrix bounds imply the physical fourth-column bound. -/
theorem exterior_entry_bound {P : Parameters} (C : Curve P) (D : Lenses) (j : ℕ)
    (t k : ℂ) (o : Offset P) (z : ℂ) (hz : z ≠ 0) (Y : Mat) (r : Fin 4)
    {A : ℝ} (hA : ‖outerConstant C j * Y * lensMatrix P D j t k o z *
      (outer C j z)⁻¹ * inftyPowers P o z‖ ≤ A) :
    ‖z ^ (Beta.tuple P j o).n * Y r 3‖ ≤ A *
      Real.exp ((P.n0 * j : ℝ) * ((phase C 3 z).re + Real.log ‖z‖ - C.l r)) := by
  have hh := (Matrix.norm_apply_le_linfty_opNorm _ r 3).trans hA
  rw [exterior_entry, norm_mul, norm_mul, norm_mul, norm_inv,
    norm_outerConstant_entry, norm_outer_entry] at hh
  have hb : ‖Y r 3‖ * ‖z ^ (offset P o).n‖ ≤
      A * Real.exp ((P.n0 * j : ℝ) * ((phase C 3 z).re - C.l r)) := by
    rw [mul_sub, Real.exp_sub, ← mul_div_assoc]
    have hp := Real.exp_pos ((P.n0 * j : ℝ) * (phase C 3 z).re)
    have hq := Real.exp_pos ((P.n0 * j : ℝ) * C.l r)
    apply (le_div_iff₀ hq).mpr
    have h := (div_le_iff₀ hp).mp (show
      (Real.exp ((P.n0 * j : ℝ) * C.l r) * ‖Y r 3‖ * ‖z ^ (offset P o).n‖) /
        Real.exp ((P.n0 * j : ℝ) * (phase C 3 z).re) ≤ A by
      simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (show
        Real.exp ((P.n0 * j : ℝ) * C.l r) * ‖Y r 3‖ *
          (Real.exp ((P.n0 * j : ℝ) * (phase C 3 z).re))⁻¹ * ‖z ^ (offset P o).n‖ ≤ A from hh))
    nlinarith
  have hn : ‖z‖ ^ (P.n0 * j) = Real.exp ((P.n0 * j : ℝ) * Real.log ‖z‖) := by
    have hh := Real.exp_natCast_mul (P.n0 * j) (Real.log ‖z‖)
    simpa only [Nat.cast_mul, Real.exp_log (norm_pos_iff.mpr hz)] using hh.symm
  rw [tuple_n_offset, pow_add, norm_mul, norm_mul]
  calc
    _ = (‖Y r 3‖ * ‖z ^ (offset P o).n‖) * ‖z ^ (P.n0 * j)‖ := by ring
    _ ≤ (A * Real.exp ((P.n0 * j : ℝ) * ((phase C 3 z).re - C.l r))) * ‖z ^ (P.n0 * j)‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by rw [norm_pow, hn, mul_assoc, ← Real.exp_add]; congr 2; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof
