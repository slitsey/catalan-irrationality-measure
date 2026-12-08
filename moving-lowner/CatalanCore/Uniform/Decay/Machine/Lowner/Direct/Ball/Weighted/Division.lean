module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Kernel
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof

theorem ediv_error (a b : ℤ) (hb : b≠0) :
    |(Int.ediv a b : ℚ)-(a:ℚ)/(b:ℚ)| ≤ 1 := by
  have hr0 := Int.emod_nonneg a hb
  have hr1 := Int.emod_lt_abs a hb
  have hbq : (b:ℚ)≠0 := by exact_mod_cast hb
  have he : (a:ℚ)=(a%b:ℤ)+(b:ℚ)*(Int.ediv a b:ℚ) := by
    exact_mod_cast (Int.emod_add_mul_ediv a b).symm
  have heq : (Int.ediv a b : ℚ)-(a:ℚ)/(b:ℚ)= -((a%b:ℤ):ℚ)/(b:ℚ) := by
    apply (eq_div_iff hbq).mpr
    field_simp
    linear_combination -he
  rw [heq,abs_div,abs_neg]
  apply (div_le_one (abs_pos.mpr hbq)).mpr
  rw [abs_of_nonneg (show (0:ℚ)≤(a%b:ℤ) by exact_mod_cast hr0)]
  exact_mod_cast hr1.le

theorem even_denominator_ne_zero (k : ℤ) (hk : k%2=0) : 1-k*k≠0 := by
  have h1 : k≠1 := by intro h; subst k; norm_num at hk
  have hn1 : k≠ -1 := by intro h; subst k; norm_num at hk
  have hcases : k≤ -2 ∨ k=0 ∨ 2≤k := by omega
  rcases hcases with h|h|h <;> intro he <;> nlinarith

def exactTerm (pole total : ℕ) (hn : ℤ) (hd index : ℕ) (c : ℤ) : ℚ :=
  let k : ℤ := (index:ℤ)-(pole:ℤ)
  if k%2=0 then (c:ℚ)*(hn:ℚ)/(2^total*(hd:ℚ)*(1-(k:ℚ)*(k:ℚ))) else 0

def roundedTerm (pole total precision : ℕ) (hn : ℤ) (hd index : ℕ) (c : ℤ) : ℤ :=
  let k : ℤ := (index:ℤ)-(pole:ℤ)
  if k%2=0 then c*hn/((2^(total-precision):ℕ)*(hd:ℤ)*(1-k*k)) else 0

theorem term_round_error (pole total precision : ℕ) (hn : ℤ) (hd index : ℕ) (c : ℤ)
    (hp : precision≤total) (hdpos : 0<hd) :
    |(roundedTerm pole total precision hn hd index c:ℚ)/2^precision-
      exactTerm pole total hn hd index c| ≤ 1/(2^precision:ℚ) := by
  let k : ℤ := (index:ℤ)-(pole:ℤ)
  by_cases hk : ((index:ℤ)-(pole:ℤ))%2=0
  · have hd0 : (hd:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
    have hden0 : ((2^(total-precision):ℕ):ℤ)*(hd:ℤ)*(1-k*k)≠0 := by
      exact mul_ne_zero (mul_ne_zero (by positivity) hd0) (even_denominator_ne_zero k hk)
    have herr := ediv_error (c*hn) (((2^(total-precision):ℕ):ℤ)*(hd:ℤ)*(1-k*k)) hden0
    have hpow : (2:ℚ)^total=2^(total-precision)*2^precision := by
      rw [←pow_add,Nat.sub_add_cancel hp]
    have he : ((c*hn:ℤ):ℚ)/
        ((((2^(total-precision):ℕ):ℤ)*(hd:ℤ)*(1-k*k):ℤ):ℚ)/(2^precision:ℚ)=
        (c:ℚ)*(hn:ℚ)/(2^total*(hd:ℚ)*(1-(k:ℚ)*(k:ℚ))) := by
      push_cast
      rw [div_div]
      congr 1
      rw [hpow]
      ring
    simp only [roundedTerm,exactTerm,hk,↓reduceIte]
    rw [←he,←sub_div,abs_div,abs_of_pos (show (0:ℚ)<2^precision by positivity)]
    exact div_le_div_of_nonneg_right herr (by positivity)
  · simp [roundedTerm,exactTerm,hk]

#print axioms ediv_error
#print axioms term_round_error
end CatalanCore.Uniform.Decay.Machine.Direct.WeightedProof
