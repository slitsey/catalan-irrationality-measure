module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholeWeights

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole

def roundedCoefficients (scale den pole : ℕ) : ℕ → List ℤ → ℤ
  | _,[] => 0
  | index,a::as =>
    let w := weight ((index:ℤ)-(pole:ℤ)).natAbs
    a*(scale:ℤ)*w.1/((den*w.2:ℕ):ℤ)+roundedCoefficients scale den pole (index+1) as

noncomputable def exactCoefficientsIntegral (den pole : ℕ) : ℕ → List ℤ → ℝ
  | _,[] => 0
  | index,a::as =>
    let w := weight ((index:ℤ)-(pole:ℤ)).natAbs
    (a:ℝ)/(den:ℝ)*(w.1:ℝ)/(w.2:ℝ)+exactCoefficientsIntegral den pole (index+1) as

 theorem roundedCoefficients_bounds (scale den pole : ℕ) (hs : 0<scale) (hd : 0<den)
    (cs : List ℤ) (index : ℕ) :
    (roundedCoefficients scale den pole index cs:ℝ)/(scale:ℝ) ≤ exactCoefficientsIntegral den pole index cs ∧
    exactCoefficientsIntegral den pole index cs ≤
      ((roundedCoefficients scale den pole index cs:ℝ)+(cs.length:ℝ))/(scale:ℝ) := by
  induction cs generalizing index with
  | nil => simp [roundedCoefficients,exactCoefficientsIntegral]
  | cons a cs ih =>
    have hh := rounded_term_bounds a (weight ((index:ℤ)-(pole:ℤ)).natAbs).1 den
      (weight ((index:ℤ)-(pole:ℤ)).natAbs).2 scale hd (weight_den_pos _) hs
    have ht := ih (index+1)
    dsimp only at hh
    simp only [roundedCoefficients,exactCoefficientsIntegral,List.length_cons,
      Int.cast_add,Nat.cast_add,Nat.cast_one]
    constructor
    · have hh' := add_le_add hh.1 ht.1
      simpa only [add_div] using hh'
    · have hh' := add_le_add hh.2 ht.2
      convert hh' using 1 <;> ring

#print axioms roundedCoefficients_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
