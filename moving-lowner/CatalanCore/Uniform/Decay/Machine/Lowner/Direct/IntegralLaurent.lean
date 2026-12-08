module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.IntegralAffine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Polynomial
/-- Chebyshev polynomials are the symmetric Laurent basis. -/
theorem chebyshev_laurent (u : ℂ) (hu : u≠0) (n : ℕ) :
    (Chebyshev.T ℂ (n:ℤ)).eval ((u+u⁻¹)/2)=(u^n+(u⁻¹)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₀ ih₁ =>
    push_cast
    rw [Chebyshev.T_add_two]
    simp only [eval_sub,eval_mul,eval_ofNat,eval_X]
    push_cast at ih₁
    rw [ih₀,ih₁]
    simp only [pow_succ]
    field_simp [hu]
    <;> ring
/-- Along a piece coordinate, the symmetric Laurent basis is a real polynomial. -/
theorem chebyshevOn_coordinate (a h t : ℝ) (hh : h≠0) (u : ℂ) (hu : u≠0)
    (he : (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4) (n : ℕ) :
    (chebyshevOn a h n t:ℂ)=(u^n+(u⁻¹)^n)/2 := by
  rw [chebyshevOn,Chebyshev.complex_ofReal_eval_T]
  have hc : ((2*(t-a)/h-1:ℝ):ℂ)=(u+u⁻¹)/2 := by
    push_cast
    rw [he]
    field_simp [Complex.ofReal_ne_zero.mpr hh]
    <;> ring
  rw [hc,chebyshev_laurent u hu]
#print axioms chebyshev_laurent
#print axioms chebyshevOn_coordinate
end CatalanCore.Uniform.Decay.Machine.Direct
