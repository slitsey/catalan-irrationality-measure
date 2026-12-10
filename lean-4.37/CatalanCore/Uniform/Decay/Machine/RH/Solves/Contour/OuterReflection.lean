module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ReflectionGauge
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem outer_reflection {P : Parameters} (C : Curve P) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    outer C j (star z) = reflectionGauge C j*entryConjugate (outer C j z)*reflectionSign := by
  have hstar : ¬0 ≤ (star z).im := by simp only [Complex.star_def,Complex.conj_im]; linarith
  have hf : star (freePhase C j)*freePhase C j = 1 := by
    simpa [Complex.star_def,freePhase_norm] using Complex.conj_mul' (freePhase C j)
  have hf2 : freePhase C j^2*star (freePhase C j) = freePhase C j := by
    calc
      _ = freePhase C j*(star (freePhase C j)*freePhase C j) := by ring
      _ = _ := by rw [hf,mul_one]
  have he (a : Fin 4) : star (Complex.exp ((P.n0*j : ℝ)*C.g a z)) =
      Complex.exp ((P.n0*j : ℝ)*star (C.g a z)) := by
    simpa only [Complex.star_def,map_mul,Complex.conj_ofReal] using
      (Complex.exp_conj (x := ((P.n0*j : ℝ) : ℂ)*C.g a z)).symm
  have hp (a : Fin 4) : phase C a (star z) = star (C.g a z) := by rw [phase,if_neg hstar,star_star]
  have hu (a : Fin 4) : phase C a z = C.g a z := by rw [phase,if_pos hz.le]
  ext r a
  rw [reflectionGauge,reflectionSign,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hra : r = a
  · subst r
    simp only [outer,entryConjugate,Matrix.map_apply,Matrix.diagonal_apply_eq,hp,hu]
    simp only [Complex.star_def,Complex.ofReal_mul,Complex.ofReal_natCast] at he hf2
    fin_cases a <;> simp [he]
    all_goals linear_combination -(Complex.exp ((P.n0 : ℂ)*(j : ℂ)*((starRingEnd ℂ) (C.g 1 z))))*hf2
  · simp [outer,entryConjugate,Matrix.diagonal_apply_ne _ hra]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof




