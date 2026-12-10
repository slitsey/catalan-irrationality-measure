module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawReflection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ReflectionRing

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
open ContourProof

noncomputable def lowerCharacter (κ : ℂ) : Mat :=
  Matrix.diagonal (![1, κ ^ 2, 1, 1] : Fin 4 → ℂ)

theorem lowerCharacter_norm_le {κ : ℂ} (hκ : ‖κ‖ = 1) : ‖lowerCharacter κ‖ ≤ 1 := by
  rw [lowerCharacter, Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro a
  fin_cases a <;> simp [norm_pow, hκ]

theorem modelFrame_reflection (p : Beta.Tuple) {sign κ w : ℂ} (d q s : ℂ)
    (hsign : star sign = sign) (hκ : ‖κ‖ = 1) (hw : w ≠ 0) :
    modelFrame p sign κ false (star w) (star d) (star q) (star s) =
      entryConjugate (modelFrame p sign κ true w d q s) * lowerCharacter κ := by
  have hκne : κ ≠ 0 := by intro he; simp [he] at hκ
  have hconj : star κ = κ⁻¹ := by simpa only [Complex.star_def] using (Complex.inv_eq_conj hκ).symm
  simp only [Complex.star_def] at hsign hconj
  rw [modelFrame_formula p sign κ false (star_ne_zero.mpr hw), modelFrame_formula p sign κ true hw]
  ext r a
  fin_cases r <;> fin_cases a <;>
    simp [modelCore, lowerCharacter, entryConjugate, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal_apply, Complex.star_def, map_mul, map_div₀, map_zpow₀, map_neg,
      map_inv₀, map_ofNat, hsign, hconj]
  all_goals field_simp

/-- The limiting model has the same lower-side character as the normalized true frame. -/
theorem CurveData.limiting_model_reflection {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) (κ t : ℂ) (o : Offset P) (parity : Fin 2) (hκ : ‖κ‖ = 1)
    {z : ℂ} (hz : z ∈ X.domain) (him : 0 < z.im) :
    X.limitingModel κ t o parity (star z) =
      entryConjugate (X.limitingModel κ t o parity z) * lowerCharacter κ := by
  have hstar : ¬0 ≤ (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
  have hH := X.coefficient_reflection z (X.domain_subset hz)
  have hw := phaseRoot_ne_zero (X.coefficient_ne z (X.domain_subset hz)) him.ne'
  have hsign : star (Solves.sign P o parity) = Solves.sign P o parity := by
    simp [Solves.sign, star_zpow₀]
  dsimp only [CurveData.limitingModel, physicalModel]
  simp only [him.le, hstar, decide_true, decide_false]
  rw [phaseRoot_reflected him.ne' hH, rowCoefficient_reflected _ him.ne' hH,
    z₂_star_nonreal him.ne', sq_star_nonreal him.ne']
  exact modelFrame_reflection _ _ _ _ hsign hκ hw

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


