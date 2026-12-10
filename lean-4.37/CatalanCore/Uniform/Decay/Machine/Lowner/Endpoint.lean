module
public import CatalanCore.Uniform.Decay.Machine.Lowner.TailPolynomial
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory

noncomputable def segmentFactor (m : ℕ) (b z : ℂ) : ℝ :=
  (((m + 1 : ℕ) : ℝ) * ((‖z‖ + (‖b‖ + 1)) / (1 / (2 * (m + 1 : ℕ) : ℝ))) ^ m) ^ 2 *
    (2 * (m + 1 : ℕ) : ℝ)

theorem segmentFactor_nonneg (m : ℕ) (b z : ℂ) : 0 ≤ segmentFactor m b z := by
  unfold segmentFactor; positivity

/-- A single endpoint atom is bounded by integration on a fixed tail segment.
The degree-dependent factor has logarithm O(m log m), so a bounded number of
such replacements has zero cost on the n² scale when m=O(n). -/
theorem weighted_endpoint_le (p : Polynomial ℂ) {m : ℕ} (hdeg : p.natDegree ≤ m)
    (b z : ℂ) (n : ℕ) (V : ℂ → ℝ) (hVcont : Continuous V) {a L M : ℝ}
    (ha : L ≤ a) (hM : ∀ t ∈ Icc (0 : ℝ) 1, V (b + (t : ℂ) * Complex.I) ≤ M) :
    Real.exp (-(n : ℝ) * a) * ‖p.eval z‖ ^ 2 ≤
      segmentFactor m b z * Real.exp ((n : ℝ) * (M - L)) *
        ∫ t in Icc (0 : ℝ) 1,
          ‖p.eval (b + (t : ℂ) * Complex.I)‖ ^ 2 * Real.exp (-(n : ℝ) * V (b + (t : ℂ) * Complex.I)) := by
  let f : ℝ → ℝ := fun t => ‖p.eval (b + (t : ℂ) * Complex.I)‖ ^ 2
  let g : ℝ → ℝ := fun t => f t * Real.exp (-(n : ℝ) * V (b + (t : ℂ) * Complex.I))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g,f]; fun_prop
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ Real.exp ((n : ℝ) * M) * g t := by
    have hh : 1 ≤ Real.exp ((n : ℝ) * M) * Real.exp (-(n : ℝ) * V (b + (t : ℂ) * Complex.I)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have := mul_le_mul_of_nonneg_left (hM t ht) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖p.eval (b + (t : ℂ) * Complex.I)‖)
    dsimp [f,g]
    nlinarith only [hh']
  have hI : (∫ t in Icc (0 : ℝ) 1, f t) ≤
      Real.exp ((n : ℝ) * M) * ∫ t in Icc (0 : ℝ) 1, g t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hf.integrableOn_Icc (hg.const_mul _).integrableOn_Icc
      measurableSet_Icc hpoint
  have hp : ‖p.eval z‖ ^ 2 ≤ segmentFactor m b z * ∫ t in Icc (0 : ℝ) 1, f t := by
    have hh := polynomial_eval_sq_le_segment p hdeg b z
    dsimp [segmentFactor,f]
    nlinarith only [hh]
  have hg0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1, g t := integral_nonneg fun t => by dsimp [g,f]; positivity
  have he : Real.exp (-(n : ℝ) * a) * Real.exp ((n : ℝ) * M) ≤ Real.exp ((n : ℝ) * (M - L)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc
    _ ≤ Real.exp (-(n : ℝ) * a) * (segmentFactor m b z *
        (Real.exp ((n : ℝ) * M) * ∫ t in Icc (0 : ℝ) 1, g t)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hI (segmentFactor_nonneg _ _ _))) (Real.exp_pos _).le
    _ = segmentFactor m b z * (Real.exp (-(n : ℝ) * a) * Real.exp ((n : ℝ) * M)) *
        ∫ t in Icc (0 : ℝ) 1, g t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (segmentFactor_nonneg _ _ _)) hg0

end CatalanCore.Uniform.Decay.Machine.Lowner
