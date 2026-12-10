module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.LensLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OpeningReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
open ContourProof

/-- Only the row opening remains, so the local lens reflects without a column sign. -/
theorem CurveData.local_lens_reflection {P : Parameters} {C : Curve P} {D : Lenses} {δ : ℝ}
    (X : CurveData C D) (hD : D.Adapted C δ) (j : ℕ) (t k : ℂ) (o : Offset P)
    {z : ℂ} (hz : z ∈ X.domain) (him : 0 < z.im) :
    lensMatrix P D j t k o (star z) = entryConjugate (lensMatrix P D j t k o z) := by
  have hr : rawRowWeight (Beta.tuple P j o) t false (star z) =
      -star (rawRowWeight (Beta.tuple P j o) t false z) := by
    simpa only [rawRowWeight, Bool.false_eq_true, ite_false] using
      rawRowWeight_star_nonreal (Beta.tuple P j o) t false him.ne'
  rw [X.lensMatrix_local hD j t k o (X.domain_reflected hz), X.lensMatrix_local hD j t k o hz,
    z₂_star_nonreal him.ne', hr, signedOpening_reflection_neg hD.rowLeft_upper him,
    entryConjugate_mul, entryConjugate_add, entryConjugate_add, entryConjugate_one,
    entryConjugate_single, entryConjugate_single, star_zpow₀]

/-- The lower outer inverse differs from its conjugate by a unitary character. -/
theorem outer_inverse_reflection {P : Parameters} (C : Curve P) (j : ℕ)
    {z : ℂ} (him : 0 < z.im) :
    (outer C j (star z))⁻¹ = entryConjugate ((outer C j z)⁻¹) * lowerCharacter (gapPhase C j) := by
  have hs : ¬0 ≤ (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
  have hκ := gapPhase_norm C j
  have hκne : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hconj : star (gapPhase C j) = (gapPhase C j)⁻¹ := by
    simpa only [Complex.star_def] using (Complex.inv_eq_conj hκ).symm
  have he (a : Fin 4) : star (Complex.exp ((P.n0*j : ℝ)*C.g a z)) =
      Complex.exp ((P.n0*j : ℝ)*star (C.g a z)) := by
    simpa only [Complex.star_def, map_mul, Complex.conj_ofReal] using
      (Complex.exp_conj (x := ((P.n0*j : ℝ) : ℂ)*C.g a z)).symm
  simp only [Complex.star_def, Complex.ofReal_mul, Complex.ofReal_natCast] at he hconj
  have hp (a : Fin 4) : phase C a (star z) = star (C.g a z) := by rw [phase, if_neg hs, star_star]
  have hu (a : Fin 4) : phase C a z = C.g a z := by rw [phase, if_pos him.le]
  have hd (f : Fin 4 → ℂ) : ∀ a : Fin 4, Complex.exp (f a) * (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a ≠ 0 := by
    intro a
    fin_cases a <;> simp [Complex.exp_ne_zero, freePhase]
  simp only [outer, hp, hu]
  rw [StepsProof.diagonal_inv _ (hd _), StepsProof.diagonal_inv _ (hd _)]
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [entryConjugate, lowerCharacter, Matrix.mul_apply, Fin.sum_univ_succ,
      Seams.freePhase_eq_gapPhase_inv, Complex.star_def,
      map_mul, map_inv₀, he, hconj]
  all_goals field_simp

/-- Reflection transfers the entire normalized true frame to the lower half-plane. -/
theorem CurveData.normalized_frame_reflection {P : Parameters} (hP : Admissible P)
    {C : Curve P} {D : Lenses} {δ : ℝ} (X : CurveData C D) (hD : D.Adapted C δ) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ∈ X.domain → 0 < z.im → ∀ j : ℕ, 1 ≤ j → ∀ t k o,
    X.actualFrame j t k o (star z) * lensMatrix P D j t k o (star z) * (outer C j (star z))⁻¹ =
      entryConjugate (X.actualFrame j t k o z * lensMatrix P D j t k o z * (outer C j z)⁻¹) *
        lowerCharacter (gapPhase C j) := by
  filter_upwards [X.actual_frame_reflection hP] with z hz hzd him j hj t k o
  rw [hz hzd him.ne' j hj t k o, X.local_lens_reflection hD j t k o hzd him,
    outer_inverse_reflection C j him, entryConjugate_mul, entryConjugate_mul]
  simp only [Matrix.mul_assoc]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge



