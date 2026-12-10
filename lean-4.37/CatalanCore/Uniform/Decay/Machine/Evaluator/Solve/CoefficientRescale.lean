module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBranch

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open Lowner.Integrals.Coefficients

/-- Fixed rational scaling of the radical normalizer. -/
def scaledNormalizer (s : ℚ) (M : ℚ×ℚ) : ℚ×ℚ := (s*M.1,s*M.2)

theorem normalizer_scaled (s : ℚ) (M : ℚ×ℚ) :
    normalizer (scaledNormalizer s M)=(s : ℂ)*normalizer M := by
  simp only [normalizer,scaledNormalizer,Rat.cast_mul]
  ring

/-- Integer rescaling changes no represented integrand: R↦s²R, B↦stB,
D↦tD, M↦sM. The denominator specialization can therefore use integer midpoints. -/
theorem descriptor_integrand_rescale (L : Layout) (M : ℚ×ℚ) (K s d : ℚ)
    (hs : s≠0) (hd : d≠0) (x x' : Fin L.parameterCount → ℝ)
    (hB : ∀ t,blockValue L .numerator x' t=(s : ℂ)*d*blockValue L .numerator x t)
    (hD : ∀ t,blockValue L .denominator x' t=(d : ℂ)*blockValue L .denominator x t)
    (y : ℝ → ℂ) (t : ℝ) :
    (descriptor L (scaledNormalizer s M) K).integrand x' y t=(descriptor L M K).integrand x y t := by
  rw [descriptor_integrand,descriptor_integrand,hB,hD,normalizer_scaled]
  have hsc : (s : ℂ)≠0 := by exact_mod_cast hs
  have hdc : (d : ℂ)≠0 := by exact_mod_cast hd
  have he : (K : ℂ)*((d : ℂ)*blockValue L .denominator x t)*((s : ℂ)*normalizer M)*y t =
      ((s : ℂ)*d)*((K : ℂ)*blockValue L .denominator x t*normalizer M*y t) := by ring
  rw [he]
  exact mul_div_mul_left _ _ (mul_ne_zero hsc hdc)

 theorem descriptor_poly_rescale (L : Layout) (M : ℚ×ℚ) (K s : ℚ)
    (x x' : Fin L.parameterCount → ℝ)
    (hR : ∀ t,blockValue L .radicand x' t=(s : ℂ)^2*blockValue L .radicand x t)
    (t : ℝ) (y : ℂ) :
    polyVal (descriptor L (scaledNormalizer s M) K).P x' t y=
      (s : ℂ)^2*polyVal (descriptor L M K).P x t y := by
  rw [descriptor_poly,descriptor_poly,hR,normalizer_scaled]
  ring

#print axioms descriptor_integrand_rescale
#print axioms descriptor_poly_rescale

end CatalanCore.Uniform.Decay.Machine.SolveAux
