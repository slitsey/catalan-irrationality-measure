module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientEncode
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Complex Set Polynomial MeasureTheory

/-- Value identity at any fixed degree capacity, as used by the composed solver.
The degree bounds are finite polynomial-format facts. -/
theorem normalized_integrand (L : Layout) (M : ℚ×ℚ) (K : ℚ) (R B D : Polynomial ℂ)
    (hR : R.natDegree<L.radCount) (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount)
    (y : ℝ→ℂ) (hM : normalizer M≠0) (t : ℝ) :
    (descriptor L M K).integrand (encode L R B D) (fun t=>y t/normalizer M) t=
      B.eval (t : ℂ)/((K : ℂ)*D.eval (t : ℂ)*y t) := by
  rw [encoded_integrand L M K R B D hR hB hD]
  congr 1
  field_simp [hM]

 theorem scaled_integral (L : Layout) (M : ℚ×ℚ) (K : ℚ) (R B D : Polynomial ℂ)
    (hR : R.natDegree<L.radCount) (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount)
    (y : ℝ→ℂ) (hM : normalizer M≠0) (hK : K≠0) :
    (K : ℂ)*(∫t in Ioo (0 : ℝ) 1,
      (descriptor L M K).integrand (encode L R B D) (fun t=>y t/normalizer M) t)=
      ∫t in Ioo (0 : ℝ) 1,B.eval (t : ℂ)/(D.eval (t : ℂ)*y t) := by
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [normalized_integrand L M K R B D hR hB hD y hM t]
  have hk : (K : ℂ)≠0 := by exact_mod_cast hK
  rw [←mul_div_assoc]
  simpa only [mul_assoc] using mul_div_mul_left (B.eval (t : ℂ)) (D.eval (t : ℂ)*y t) hk

#print axioms scaled_integral
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
