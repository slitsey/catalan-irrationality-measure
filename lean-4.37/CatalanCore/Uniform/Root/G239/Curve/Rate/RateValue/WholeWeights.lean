module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.WholeArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.FloorBounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralAffine

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
open Polynomial Polynomial.Chebyshev MeasureTheory

 theorem weight_den_pos (n : ℕ) : 0<(weight n).2 := by
  by_cases h0 : n=0
  · subst n; decide
  by_cases he : n%2=0
  · have hn : 2≤n := by omega
    have hsq : 2≤n*n := by nlinarith
    simp only [weight,if_neg h0,if_pos he]
    omega
  · simp [weight,h0,he]

 theorem weight_value (n : ℕ) :
    ((weight n).1:ℝ)/((weight n).2:ℝ)=
      1/2*((1+(-1:ℝ)^n)/(1-(n:ℝ)^2)) := by
  by_cases h0 : n=0
  · subst n; norm_num [weight]
  by_cases he : n%2=0
  · have hn : 2≤n := by omega
    have hsq : 1≤n*n := by nlinarith
    have hnR : (2:ℝ)≤n := by exact_mod_cast hn
    have hcast : ((n*n-1:ℕ):ℝ)=(n:ℝ)^2-1 := by
      rw [Nat.cast_sub hsq]; push_cast; ring
    have hp : (-1:ℝ)^n=1 := (Nat.even_iff.mpr he).neg_one_pow
    simp only [weight,if_neg h0,if_pos he,hcast,hp,Int.cast_neg,Int.cast_one]
    have hd : (n:ℝ)^2-1≠0 := by nlinarith
    have hd' : 1-(n:ℝ)^2≠0 := by nlinarith
    field_simp [hd,hd']
    <;> ring
  · have hp : (-1:ℝ)^n = -1 := (Nat.odd_iff.mpr (by omega : n%2=1)).neg_one_pow
    simp [weight,h0,he,hp]

 theorem weight_integral (n : ℕ) :
    (∫ s in (0:ℝ)..1, (T ℝ (n:ℤ)).eval (2*s-1))=
      ((weight n).1:ℝ)/((weight n).2:ℝ) := by
  rw [weight_value]
  simpa only [CatalanCore.Uniform.Decay.Machine.Direct.chebyshevOn,
    sub_zero,div_one,zero_add] using
    CatalanCore.Uniform.Decay.Machine.Direct.integral_chebyshevOn 0 1 (by norm_num) n

#print axioms weight_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Whole
