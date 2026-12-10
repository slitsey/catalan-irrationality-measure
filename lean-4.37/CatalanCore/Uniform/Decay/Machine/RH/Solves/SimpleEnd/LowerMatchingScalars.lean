module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenLowerLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CbOpeningCoefficient
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RootReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
open ContourProof

def lowerOpeningCharacter {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ) : ℂ :=
  ![1,1,(gapPhase C j)⁻¹,(gapPhase C j)⁻¹,gapPhase C j ^ 2,1] k

theorem physicalBandWeight_star (P : Parameters) (o : Offset P) (parity : Fin 2)
    (t : ℂ) {z : ℂ} (him : z.im ≠ 0) (k : Fin 6) :
    physicalBandWeight P o parity (star t) (star z) k =
      (if k = 0 ∨ k = 4 ∨ k = 5 then -1 else 1) * star (physicalBandWeight P o parity t z k) := by
  have hq := z₂_star_nonreal him
  have hs := sq_star_nonreal him
  simp only [Complex.star_def] at hq hs
  fin_cases k <;> simp [physicalBandWeight, offsetRow, offsetColumn, leftWeight, rightWeight,
    sign, hq, hs, star_mul', star_div₀, star_zpow₀, star_sub, star_one]
  all_goals ring

theorem rawOpeningWeight_star (P : Parameters) (j : ℕ) (o : Offset P) (t : ℂ)
    {z : ℂ} (him : z.im ≠ 0) (k : Fin 6) :
    rawOpeningWeight P k j (star t) o (star z) =
      (if k = 0 ∨ k = 4 ∨ k = 5 then -1 else 1) * star (rawOpeningWeight P k j t o z) := by
  fin_cases k <;> simp [rawOpeningWeight]
  all_goals first
    | exact rawRowWeight_star_nonreal _ _ _ him
    | exact columnProduct_star _ z

/-- Reflection of the upper nominal identity gives the exact lower row/column coefficient. -/
theorem EndDisc.lower_raw_cancellation {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} {E : EndpointPhases C k} (B : EndDisc E) (hk : k ≠ 1)
    (j : ℕ) (t : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*reflectedScalar E.A z) *
      physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k =
      lowerOpeningCharacter C k j * rawOpeningWeight P k j t o z := by
  have hsi : 0 < (star z).im := by simpa [Complex.star_def] using neg_pos.mpr him
  have he := B.raw_cancellation hP hk j (star t) o (B.phaseDisc.star_mem hz) hsi
  rw [physicalBandWeight_star P o _ t him.ne k, rawOpeningWeight_star P j o t him.ne k] at he
  have hh := congrArg star he
  have hκ : star (gapPhase C j) = (gapPhase C j)⁻¹ := by
    simpa only [Complex.star_def] using (Complex.inv_eq_conj (gapPhase_norm C j)).symm
  have hexp : star (Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A (star z))) =
      Complex.exp (((P.n0*j : ℝ) : ℂ)*reflectedScalar E.A z) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    rfl
  simp only [star_mul', star_star, hexp] at hh
  fin_cases k <;> norm_num at hk
  all_goals simp [openingCharacter, lowerOpeningCharacter, hκ] at hh ⊢
  all_goals first | exact hh | linear_combination -hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

