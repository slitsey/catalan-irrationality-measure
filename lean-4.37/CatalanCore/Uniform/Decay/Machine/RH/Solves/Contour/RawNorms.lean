module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FactorNorms
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

theorem rawRowWeight_product (p : Beta.Tuple) (t : ℂ) (right : Bool) (z : ℂ) :
    rawRowWeight p t right z = -(Real.pi*Complex.I) * (if right then t/2 else 1) / Beta.sq z * rowProduct p z := by
  dsimp [rawRowWeight,rowProduct]
  ring

/-- The physical row jump retains only a bounded offset factor after its nominal phase. -/
theorem normalized_row_weight_norm {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (t : ℂ) (right : Bool) (o : Offset P) {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ‖Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 x)-C.g 2 x)) *
      rawRowWeight (Beta.tuple P j o) t right x‖ =
      ‖-(Real.pi*Complex.I) * (if right then t/2 else 1) / Beta.sq x * offsetRow P o 0 x‖ *
        Real.exp ((P.n0*j : ℝ) * C.rowPhase x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h0
  have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1
  have hA : 1-1/(x : ℂ) ≠ 0 := by
    intro hh
    exact hx1 (inv_eq_one.mp (by simpa only [one_div] using (sub_eq_zero.mp hh).symm))
  have he : Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 x)-C.g 2 x)) *
      rawRowWeight (Beta.tuple P j o) t right x =
      (-(Real.pi*Complex.I) * (if right then t/2 else 1) / Beta.sq x * offsetRow P o 0 x) *
        (Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 x)-C.g 2 x)) * rowProduct (Beta.nominal P j) x) := by
    rw [rawRowWeight_product,rowProduct_tuple P j o hx0 hA]
    ring
  rw [he,norm_mul,normalized_row_norm hP C j h0 h1]

/-- The column jump has its exact colPhase exponent on the physical interval. -/
theorem normalized_column_norm {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ‖Complex.exp ((P.n0*j : ℝ) * (star (C.g 2 x)-C.g 3 x)) *
      columnProduct (Beta.nominal P j) x‖ = Real.exp ((P.n0*j : ℝ) * C.colPhase x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h0)
  have hx1 : (1 : ℂ)-(x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr h1))
  rw [norm_mul,Complex.norm_exp,nominal_column_norm P j hx0 hx1,← Real.exp_add]
  congr 1
  have he : (1 : ℂ)-(x : ℂ) = ((1-x : ℝ) : ℂ) := by push_cast; rfl
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.1)
  simp only [columnLog,Curve.colPhase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.sub_re,Complex.star_def,Complex.conj_re,mul_zero,sub_zero]
  rw [he,Complex.norm_of_nonneg (sub_pos.mpr h1).le,Complex.norm_of_nonneg h0.le]
  field_simp [hn]
  ring


/-- The first-lens entry has precisely the lensPhase exponent, apart from its fixed offset. -/
theorem normalized_first_lens_norm {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (o : Offset P) (x : ℂ) :
    ‖Complex.exp ((P.n0*j : ℝ) * (star (C.g 1 x)-C.g 0 x)) *
      Beta.z₂ x ^ (2*(Beta.tuple P j o).g)‖ =
      ‖Beta.z₂ x ^ (2*(offset P o).g)‖ * Real.exp ((P.n0*j : ℝ) * C.lensPhase x) := by
  rw [norm_mul,Complex.norm_exp,norm_zpow_exp (Beta.z₂_ne_zero (x : ℂ)),
    norm_zpow_exp (Beta.z₂_ne_zero (x : ℂ))]
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  rw [StepsProof.tuple_add_offset]
  have hn : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hP.1)
  simp only [StepsProof.addTuple,Beta.nominal,Parameters.g,offset,Curve.lensPhase,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.star_def,Complex.conj_re,
    mul_zero,sub_zero]
  push_cast
  field_simp [hn]
  ring


/-- The full column weight differs from its nominal exponential by its fixed offset. -/
theorem normalized_column_weight_norm {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (o : Offset P) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ‖Complex.exp ((P.n0*j : ℝ) * (star (C.g 2 x)-C.g 3 x)) *
      columnProduct (Beta.tuple P j o) x‖ =
      ‖offsetColumn P o x‖ * Real.exp ((P.n0*j : ℝ) * C.colPhase x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h0)
  have hx1 : (1 : ℂ)-(x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (sub_pos.mpr h1))
  rw [columnProduct_tuple P j o hx0 hx1]
  rw [show Complex.exp ((P.n0*j : ℝ) * (star (C.g 2 x)-C.g 3 x)) *
      (columnProduct (Beta.nominal P j) x * offsetColumn P o x) =
      offsetColumn P o x * (Complex.exp ((P.n0*j : ℝ) * (star (C.g 2 x)-C.g 3 x)) *
      columnProduct (Beta.nominal P j) x) by ring]
  rw [norm_mul,normalized_column_norm hP C j h0 h1]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
