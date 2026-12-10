module

public import OAI.NumberTheory.Catalan.Polynomial.CentralCoefficients
public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open OAI.InternalCatalan

theorem centralCoeffKernel_step_nat (n : ℕ) :
    ((n+2:ℕ):ℚ)*centralCoeffKernel (n+2:ℕ) =
      ((n+1:ℕ):ℚ)*centralCoeffKernel (n:ℤ) := by
  by_cases hn : n % 2 = 0
  · have he : n = 2*(n/2) := by omega
    generalize n/2 = m at he
    subst n
    have he' : ((2*m+2:ℕ):ℤ) = 2*((m+1:ℕ):ℤ) := by omega
    rw [he',centralCoeffKernel_two_mul]
    have he'' : ((2*m:ℕ):ℤ) = 2*(m:ℤ) := by omega
    rw [he'',centralCoeffKernel_two_mul]
    exact centralCoeff_step m
  · rw [centralCoeffKernel_of_odd (by omega : ((n+2:ℕ):ℤ)%2 ≠ 0),
      centralCoeffKernel_of_odd (by omega : (n:ℤ)%2 ≠ 0)]
    simp

theorem moments_nonnegative_zero (J : ℤ → ℂ)
    (h0 : J 0 = 0) (h1 : J 1 = 0)
    (hrec : ∀ k : ℤ, ((k+1:ℤ):ℂ)*J k = ((k+2:ℤ):ℂ)*J (k+2)) :
    ∀ n : ℕ, J n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact h0
    rcases n with _ | n
    · exact h1
    have hh := hrec (n:ℤ)
    rw [ih n (by omega),mul_zero] at hh
    push_cast at hh
    have hc : (n:ℂ)+2 ≠ 0 := by exact_mod_cast (show (n:ℤ)+2 ≠ 0 by omega)
    have hj := (mul_eq_zero.mp hh.symm).resolve_left hc
    simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one, show (n:ℤ)+1+1 = (n:ℤ)+2 by ring] using hj

theorem moments_negative (J : ℤ → ℂ) (C : ℂ)
    (h0 : J 0 = 0) (hm : J (-1) = C)
    (hrec : ∀ k : ℤ, ((k+1:ℤ):ℂ)*J k = ((k+2:ℤ):ℂ)*J (k+2)) :
    ∀ n : ℕ, J (-(n:ℤ)-1) = C*(centralCoeffKernel (n:ℤ):ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simpa using hm
    rcases n with _ | n
    · have hh := hrec (-2)
      norm_num at hh
      simpa [centralCoeffKernel_of_odd (by decide : (1:ℤ)%2 ≠ 0)] using hh
    have hh := hrec (-(n:ℤ)-3)
    have he : -(n:ℤ)-3+2 = -(n:ℤ)-1 := by ring
    rw [he,ih n (by omega)] at hh
    have hc : (((n+2:ℕ):ℂ))* (centralCoeffKernel ((n+2:ℕ):ℤ):ℂ) =
        (((n+1:ℕ):ℂ))* (centralCoeffKernel (n:ℤ):ℂ) := by
      exact_mod_cast centralCoeffKernel_step_nat n
    have hn : ((n+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    apply mul_left_cancel₀ hn
    push_cast at hh hc ⊢
    have he' : -((n:ℤ)+1+1)-1 = -(n:ℤ)-3 := by ring
    simp only [Nat.cast_succ,he', show (n:ℤ)+1+1 = (n:ℤ)+2 by ring]
    rw [show -((n:ℤ)+2)-1 = -(n:ℤ)-3 by ring]
    linear_combination -hh - C*hc

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
