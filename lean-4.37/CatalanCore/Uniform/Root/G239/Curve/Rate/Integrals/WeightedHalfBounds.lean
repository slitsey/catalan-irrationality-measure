module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.WeightedHalfArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FloorSum

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

theorem weightedHalfWeight_den_pos (right : Bool) (n : ℕ) : 0<(weightedHalfWeight right n).2 := by
  unfold weightedHalfWeight
  split_ifs <;> exact halfWeight_den_pos n

def weightedRoundedCoefficients (right : Bool) (scale den pole : ℕ) : ℕ → List ℤ → ℤ
  | _,[] => 0
  | index,a::as =>
    let w := weightedHalfWeight right ((index : ℤ)-(pole : ℤ)).natAbs
    a*(scale : ℤ)*w.1/((den*w.2 : ℕ) : ℤ)+weightedRoundedCoefficients right scale den pole (index+1) as

noncomputable def weightedExactIntegral (right : Bool) (den pole : ℕ) : ℕ → List ℤ → ℝ
  | _,[] => 0
  | index,a::as =>
    let w := weightedHalfWeight right ((index : ℤ)-(pole : ℤ)).natAbs
    (a : ℝ)/(den : ℝ)*(w.1 : ℝ)/(w.2 : ℝ)+weightedExactIntegral right den pole (index+1) as

theorem weightedRoundedCoefficients_bounds (right : Bool) (scale den pole : ℕ)
    (hs : 0<scale) (hd : 0<den) (cs : List ℤ) (index : ℕ) :
    (weightedRoundedCoefficients right scale den pole index cs : ℝ)/(scale : ℝ)≤weightedExactIntegral right den pole index cs ∧
    weightedExactIntegral right den pole index cs≤
      ((weightedRoundedCoefficients right scale den pole index cs : ℝ)+(cs.length : ℝ))/(scale : ℝ) := by
  induction cs generalizing index with
  | nil => simp [weightedRoundedCoefficients,weightedExactIntegral]
  | cons a cs ih =>
    have hh := rounded_term_bounds a (weightedHalfWeight right ((index : ℤ)-(pole : ℤ)).natAbs).1 den
      (weightedHalfWeight right ((index : ℤ)-(pole : ℤ)).natAbs).2 scale hd (weightedHalfWeight_den_pos right _) hs
    have ht := ih (index+1)
    dsimp only at hh
    simp only [weightedRoundedCoefficients,weightedExactIntegral,List.length_cons,Int.cast_add,Nat.cast_add,Nat.cast_one]
    constructor
    · simpa only [add_div] using add_le_add hh.1 ht.1
    · convert add_le_add hh.2 ht.2 using 1 <;> ring

#print axioms weightedRoundedCoefficients_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
