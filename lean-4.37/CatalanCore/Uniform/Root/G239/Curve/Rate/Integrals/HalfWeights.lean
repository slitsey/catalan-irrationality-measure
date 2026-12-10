module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.BasisValues
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HalfArithmetic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Polynomial.Chebyshev MeasureTheory

 theorem integral_chebyshev_left (n : ℕ) (hn : n ≠ 1) :
    (∫ x in (-1:ℝ)..0, (T ℝ (n:ℤ)).eval x)=
      ((n:ℝ)*(quarterSin n:ℝ)+(-1:ℝ)^n)/(1-(n:ℝ)^2) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (CatalanCore.Uniform.Decay.Machine.Direct.chebyshevPrimitive n).hasDerivAt x)
    ((CatalanCore.Uniform.Decay.Machine.Direct.chebyshevPrimitive n).derivative.continuous.intervalIntegrable (-1) 0)
  simp only [CatalanCore.Uniform.Decay.Machine.Direct.chebyshevPrimitive_derivative,
    eval_mul,eval_C,intervalIntegral.integral_const_mul] at hFTC
  have hleft : (CatalanCore.Uniform.Decay.Machine.Direct.chebyshevPrimitive n).eval (-1)=
      -(-1:ℝ)^n := by
    simp [CatalanCore.Uniform.Decay.Machine.Direct.chebyshevPrimitive,T_eval_neg_one,
      Int.cast_negOnePow_natCast]
  have hright : (CatalanCore.Uniform.Decay.Machine.Direct.chebyshevPrimitive n).eval 0=
      (n:ℝ)*(quarterSin n:ℝ) := by
    simp [CatalanCore.Uniform.Decay.Machine.Direct.chebyshevPrimitive,chebyshev_T_derivative_zero]
  rw [hleft,hright] at hFTC
  have hden : 1-(n:ℝ)^2 ≠ 0 := by
    have hne : (n:ℝ) ≠ 1 := by exact_mod_cast hn
    have hnn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    intro hz
    apply hne
    exact (sq_eq_sq₀ hnn zero_le_one).mp (by linarith)
  apply (eq_div_iff hden).mpr
  linarith [hFTC]

 theorem halfWeight_value (n : ℕ) (hn : n ≠ 1) :
    ((halfWeight n).1:ℝ)/((halfWeight n).2:ℝ)=
      (((n:ℝ)*(quarterSin n:ℝ)+(-1:ℝ)^n)/(1-(n:ℝ)^2))/2 := by
  by_cases h0 : n=0
  · subst n; norm_num [halfWeight,quarterSin]
  have hnn : 2≤n := by omega
  have hsq : 1≤n*n := by nlinarith
  have hcast : ((n*n-1:ℕ):ℝ)=(n:ℝ)^2-1 := by
    rw [Nat.cast_sub hsq]; push_cast; ring
  have hnR : (2:ℝ)≤n := by exact_mod_cast hnn
  have hden : (n:ℝ)^2-1≠0 := by nlinarith
  have hden' : 1-(n:ℝ)^2≠0 := by nlinarith
  by_cases h2 : n%2=0
  · have hp : (-1:ℝ)^n=1 := (Nat.even_iff.mpr h2).neg_one_pow
    have hq : quarterSin n=0 := by unfold quarterSin; split_ifs <;> omega
    simp only [halfWeight,if_neg h0,if_neg hn,if_pos h2,Int.cast_neg,Int.cast_one,
      Nat.cast_mul,Nat.cast_ofNat,hcast,hq,Int.cast_zero,mul_zero,zero_add,hp]
    field_simp [hden,hden']
    <;> ring
  · have hp : (-1:ℝ)^n = -1 := (Nat.odd_iff.mpr (by omega : n%2=1)).neg_one_pow
    have hq : quarterSin n = if n%4=3 then -1 else 1 := by
      unfold quarterSin; split_ifs <;> omega
    simp only [halfWeight,if_neg h0,if_neg hn,if_neg h2,Nat.cast_mul,Nat.cast_ofNat,hcast,hp,hq]
    split_ifs <;> push_cast <;> field_simp [hden,hden'] <;> ring

 theorem halfWeight_integral (n : ℕ) :
    (∫ s in (0:ℝ)..(1/2:ℝ), (T ℝ (n:ℤ)).eval (2*s-1))=
      ((halfWeight n).1:ℝ)/((halfWeight n).2:ℝ) := by
  by_cases hn : n=1
  · subst n
    norm_num [halfWeight,T_one]
    have hd (x : ℝ) : HasDerivAt (fun s : ℝ => s^2-s) (2*x-1) x := by
      simpa only [Pi.sub_def,Pi.pow_apply,id_eq,pow_one,Nat.reduceSub,Nat.cast_ofNat,mul_one] using
        ((hasDerivAt_id x).pow 2).sub (hasDerivAt_id x)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=(0:ℝ)) (b:=(1/2:ℝ)) (fun x _ => hd x)
      ((by fun_prop : Continuous (fun s : ℝ => 2*s-1)).intervalIntegrable _ _)
    norm_num at hint
    exact hint
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f:=fun x => (T ℝ (n:ℤ)).eval x) (a:=(0:ℝ)) (b:=(1/2:ℝ))
    (by norm_num : (2:ℝ)≠0) (-1)
  norm_num at hcomp
  rw [halfWeight_value n hn,← integral_chebyshev_left n hn]
  convert hcomp using 1 <;> ring

#print axioms halfWeight_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals





