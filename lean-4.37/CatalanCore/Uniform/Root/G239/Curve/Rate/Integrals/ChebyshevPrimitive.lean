module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralChebyshev

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Polynomial Polynomial.Chebyshev MeasureTheory

noncomputable def chebyshevPrimitive (n : ℤ) (x : ℝ) : ℝ :=
  (T ℝ (n+1)).eval x/(2*(n+1))-(T ℝ (n-1)).eval x/(2*(n-1))

theorem chebyshevPrimitive_hasDerivAt (n : ℤ) (hplus : n+1 ≠ 0) (hminus : n-1 ≠ 0)
    (x : ℝ) : HasDerivAt (chebyshevPrimitive n) ((T ℝ n).eval x) x := by
  have hp : (n : ℝ)+1 ≠ 0 := by exact_mod_cast hplus
  have hm : (n : ℝ)-1 ≠ 0 := by exact_mod_cast hminus
  have hd := (((T ℝ (n+1)).hasDerivAt x).div_const (2*((n:ℝ)+1))).sub
    (((T ℝ (n-1)).hasDerivAt x).div_const (2*((n:ℝ)-1)))
  have hT := congrArg (fun p : ℝ[X] => p.eval x) (two_mul_T_eq_U_sub_U ℝ (n-2))
  have hn2 : n-2+2=n := by omega
  rw [hn2] at hT
  simp only [eval_mul,eval_ofNat,eval_sub] at hT
  convert hd using 1
  · rfl
  · simp only [T_derivative_eq_U,eval_mul,eval_intCast]
    push_cast
    have hp2 : 2*((n:ℝ)+1) ≠ 0 := mul_ne_zero (by norm_num) hp
    have hm2 : 2*((n:ℝ)-1) ≠ 0 := mul_ne_zero (by norm_num) hm
    have heq : n+1-1=n := by omega
    have heq' : n-1-1=n-2 := by omega
    rw [heq,heq']
    field_simp
    nlinarith [hT]

theorem integral_chebyshev_between (n : ℤ) (hplus : n+1 ≠ 0) (hminus : n-1 ≠ 0)
    (a b : ℝ) :
    (∫ x in a..b, (T ℝ n).eval x)=chebyshevPrimitive n b-chebyshevPrimitive n a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact chebyshevPrimitive_hasDerivAt n hplus hminus x
  · exact (T ℝ n).continuous.intervalIntegrable _ _

#print axioms chebyshevPrimitive_hasDerivAt
#print axioms integral_chebyshev_between
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
