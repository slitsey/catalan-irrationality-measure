module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Bounds

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof

/-- The normalized physical solution is the product of the bounded chart quotient and frame. -/
theorem normalized_product (A Y F L O : Mat) (hF : IsUnit F) :
    (A * Y * F⁻¹) * (F * L * O) = A * Y * L * O := by
  calc
    _ = (A * Y) * ((F⁻¹ * F) * L * O) := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det F).mp hF)]; simp [Matrix.mul_assoc]

/-- Row bounds suffice when only selected rows of the inverse frame are bounded. -/
theorem inverse_product_row_bound (H E : Mat) (r : Fin 4) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : ‖E⁻¹ r‖ ≤ A) (hH : ‖H⁻¹‖ ≤ B) :
    ‖(H * E)⁻¹ r‖ ≤ 4 * A * B := by
  rw [Matrix.mul_inv_rev]
  change ‖E⁻¹ r ᵥ* H⁻¹‖ ≤ _
  exact (LimitProof.norm_vecMul_le _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num)) hH (norm_nonneg _) (by positivity))

/-- A diagonal with nonzero entries has the entrywise reciprocal as inverse. -/
theorem diagonal_inv (d : Fin 4 → ℂ) (hd : ∀ a, d a ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun a => (d a)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst b
    simp [hd]
  · simp [Matrix.diagonal_apply, hab]

/-- The first lens changes only column zero. -/
theorem firstLens_column (Y : Mat) (c : ℂ) (r a : Fin 4) (ha : a ≠ 0) :
    (Y * (1 + Matrix.single (1 : Fin 4) (0 : Fin 4) c)) r a = Y r a := by
  rw [Matrix.mul_add, Matrix.mul_one]
  simp [Matrix.mul_apply, Matrix.single_apply, ha, Ne.symm ha]

/-- The first lens changes only row one. -/
theorem firstLens_row (Y : Mat) (c : ℂ) (r a : Fin 4) (hr : r ≠ 1) :
    ((1 + Matrix.single (1 : Fin 4) (0 : Fin 4) c) * Y) r a = Y r a := by
  rw [Matrix.add_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, Matrix.single_apply, hr, Ne.symm hr]

/-- The inverse of the first lens has the same single off-diagonal position. -/
theorem firstLens_inverse (c : ℂ) :
    (1 + Matrix.single (1 : Fin 4) (0 : Fin 4) c)⁻¹ = 1 + Matrix.single (1 : Fin 4) (0 : Fin 4) (-c) := by
  apply Matrix.inv_eq_right_inv
  ext r a
  fin_cases r <;> fin_cases a <;> simp [Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- The real phase is the continuous even reflection of its upper-half-plane values. -/
theorem phase_re_continuous {P : Parameters} (C : Curve P) (a : Fin 4) :
    Continuous (fun z : ℂ => (phase C a z).re) := by
  let fold : ℂ → ℂ := fun z => ⟨z.re, |z.im|⟩
  have hfold : Continuous fold :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun z : ℂ => (z.re, |z.im|))
  have hc : Continuous (fun z : ℂ => C.g a (fold z)) := by
    apply continuousOn_univ.mp
    exact (C.g_cont a).comp hfold.continuousOn (fun z _ => abs_nonneg z.im)
  have heq : (fun z : ℂ => (phase C a z).re) = fun z => (C.g a (fold z)).re := by
    funext z
    by_cases hz : 0 ≤ z.im
    · have he : fold z = z := by apply Complex.ext <;> simp [fold, abs_of_nonneg hz]
      simp [phase, hz, he]
    · have he : fold z = star z := by apply Complex.ext <;> simp [fold, abs_of_neg (lt_of_not_ge hz)]
      simp [phase, hz, he]
  rw [heq]
  exact Complex.continuous_re.comp hc

/-- The free constant gauge has unit modulus. -/
theorem norm_freePhase {P : Parameters} (C : Curve P) (j : ℕ) : ‖freePhase C j‖ = 1 := by
  have hcb : (C.g 0 C.cb).re = (C.g 1 C.cb).re := by
    have h := C.g_cb
    simpa [Complex.sub_re, sub_eq_zero] using h
  simp [freePhase, Complex.norm_exp, Complex.mul_re, hcb]

/-- The diagonal exponential has exactly its scalar real-phase modulus. -/
theorem norm_outer_entry {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ) (a : Fin 4) :
    ‖outer C j z a a‖ = Real.exp ((P.n0 * j : ℝ) * (phase C a z).re) := by
  fin_cases a <;> simp [outer, norm_mul, Complex.norm_exp, Complex.mul_re, norm_freePhase]

/-- The left normalization contributes the real constant of its own row. -/
theorem norm_outerConstant_entry {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) :
    ‖outerConstant C j a a‖ = Real.exp ((P.n0 * j : ℝ) * C.l a) := by
  fin_cases a <;> simp [outerConstant, norm_mul, Complex.norm_exp, Complex.mul_re, norm_freePhase]

#print axioms phase_re_continuous

end CatalanCore.Uniform.Decay.Machine.RH.Solves.StepsProof


