module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UpperFactorization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Uncoupling
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RowRatio
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.UniformProduct

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator Classical

noncomputable def rowRemainder {P : Parameters} (C : Curve P) (D : Lenses)
    (j : ℕ) (t : ℂ) (o : Offset P) (z : ℂ) : ℂ :=
  if z ∈ D.rowLeft then uncoupling C j o z *
    Complex.exp ((P.n0*j : ℝ) * (C.g 2 z - C.g 0 z)) *
    (rawRowWeight (Beta.tuple P j o) t false z)⁻¹ else 0

theorem upperRemainder_formula {P : Parameters} (C : Curve P) (D : Lenses)
    (j : ℕ) (t : ℂ) (o : Offset P) {z : ℂ} (him : 0 < z.im) :
    upperRemainder C D j t o z =
      Matrix.single 0 1 (uncoupling C j o z) + Matrix.single 2 1 (rowRemainder C D j t o z) := by
  have hκne : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hd : ∀ a : Fin 4,
      (![Complex.exp ((P.n0*j : ℝ) * C.g 0 z), Complex.exp ((P.n0*j : ℝ) * C.g 1 z) * (gapPhase C j)⁻¹,
        Complex.exp ((P.n0*j : ℝ) * C.g 2 z), Complex.exp ((P.n0*j : ℝ) * C.g 3 z)] : Fin 4 → ℂ) a ≠ 0 := by
    intro a
    fin_cases a <;> simp [Complex.exp_ne_zero, hκne]
  have he (a b : Fin 4) : Complex.exp ((P.n0*j : ℝ) * (C.g a z - C.g b z)) =
      Complex.exp ((P.n0*j : ℝ) * C.g a z) / Complex.exp ((P.n0*j : ℝ) * C.g b z) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_sub] at he
  unfold upperRemainder
  rw [outer_upper_diagonal C j him, StepsProof.diagonal_inv _ hd]
  by_cases ho : z ∈ D.rowLeft <;> ext r a <;> fin_cases r <;> fin_cases a <;>
    simp [uncoupling, rowRemainder, ho, Complex.exp_sub, mul_sub, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.single_apply, Matrix.diagonal_apply]
  all_goals field_simp <;> ring

/-- Positive root phase bounds the opened row correction by fixed offset factors. -/
theorem CurveData.row_remainder_bound {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} (X : CurveData C D) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.U → 0 < z.im → ∀ j : ℕ, ∀ t : ℂ, ∀ o : Offset P,
    ‖rowRemainder C D j t o z‖ ≤ ‖uncoupling C j o z‖ *
      (‖phaseRoot X.H z‖ * ‖Beta.z₂ z ^ (offset P o).g‖ *
        ‖rowCoefficient (offset P o) X.H rootCoefficient z‖⁻¹ / 2) := by
  filter_upwards [X.upper_row_ratio hP] with z hz hzU him j t o
  have hκ := gapPhase_norm C j
  have hsign : ‖Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩‖ = 1 := by simp [Solves.sign]
  have he : ‖Complex.exp (-(4 * (((P.n0*j : ℝ) : ℂ) * phaseRoot X.H z)))‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hw := (X.root_re_pos_upper hzU him).le
    have hm : (0 : ℝ) ≤ P.n0*j := by positivity
    norm_num [Complex.neg_re, Complex.mul_re]
    nlinarith
  by_cases ho : z ∈ D.rowLeft
  · rw [rowRemainder, if_pos ho, mul_assoc, norm_mul, hz hzU him j t o, norm_mul]
    have hb := mul_le_mul_of_nonneg_left he
      (norm_nonneg (phaseRoot X.H z * Beta.z₂ z ^ (offset P o).g /
        (2 * Solves.sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ * gapPhase C j ^ 2 *
          rowCoefficient (offset P o) X.H rootCoefficient z)))
    simp only [mul_one] at hb
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [norm_mul, norm_div, norm_pow, hsign, hκ, div_eq_mul_inv, mul_assoc] using hb
  · simp [rowRemainder, ho]
    positivity

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


