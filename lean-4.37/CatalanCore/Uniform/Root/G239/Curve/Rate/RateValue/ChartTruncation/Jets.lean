module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Multiply

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial

noncomputable def nextAt (p : ℂ[X]) (n : ℕ) : ℂ := if n=0 then 0 else p.coeff (n-1)

theorem nextAt_C_mul (a : ℂ) (p : ℂ[X]) (n : ℕ) :
    nextAt (C a*p) n=a*nextAt p n := by
  by_cases hn : n=0 <;> simp [nextAt,hn,coeff_C_mul]

theorem nextAt_mul {p q : ℂ[X]} {n m : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m) :
    nextAt (p*q) (n+m)=p.coeff n*nextAt q m+nextAt p n*q.coeff m := by
  by_cases hn : n=0
  · subst n
    have he := eq_C_of_natDegree_le_zero hp
    rw [he]
    simp [nextAt,coeff_C_mul]
  · by_cases hm : m=0
    · subst m
      have he := eq_C_of_natDegree_le_zero hq
      rw [he]
      simp [nextAt,hn,coeff_mul_C]
    · have hnm : n+m ≠ 0 := by omega
      simp only [nextAt,hn,hm,hnm,if_false]
      have he : n+m-1=(n-1)+(m-1)+1 := by omega
      rw [he]
      have hp' : p.natDegree ≤ (n-1)+1 := by omega
      have hq' : q.natDegree ≤ (m-1)+1 := by omega
      have hh := coeff_mul_below_top hp' hq'
      have hn' : n-1+1=n := by omega
      have hm' : m-1+1=m := by omega
      simpa only [hn',hm'] using hh

theorem nextAt_pow (p : ℂ[X]) (n r : ℕ) (hp : p.natDegree ≤ n) :
    nextAt (p^r) (r*n)=(r : ℂ)*(p.coeff n)^(r-1)*nextAt p n := by
  induction r with
  | zero => simp [nextAt]
  | succ r ih =>
    by_cases hr : r=0
    · subst r
      simp
    · have hd : (p^r).natDegree ≤ r*n :=
        natDegree_pow_le.trans (Nat.mul_le_mul_left r hp)
      rw [pow_succ,Nat.succ_mul,nextAt_mul hd hp,coeff_pow_of_natDegree_le hp,ih]
      have he : (p.coeff n)^(r-1)*p.coeff n=(p.coeff n)^r := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤r)]
      rw [Nat.add_sub_cancel_right,Nat.cast_add,Nat.cast_one]
      linear_combination (r : ℂ)*nextAt p n*he

theorem top_three_product (p q s : ℂ[X]) (a b c r k : ℕ)
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) (hs : s.natDegree ≤ c) :
    (p*q^r*s^k).coeff (a+r*b+k*c)=p.coeff a*(q.coeff b)^r*(s.coeff c)^k := by
  have hqr : (q^r).natDegree ≤ r*b := natDegree_pow_le.trans (Nat.mul_le_mul_left r hq)
  have hsk : (s^k).natDegree ≤ k*c := natDegree_pow_le.trans (Nat.mul_le_mul_left k hs)
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add hp hqr)) hsk,
    coeff_mul_add_eq_of_natDegree_le hp hqr,coeff_pow_of_natDegree_le hq,coeff_pow_of_natDegree_le hs]

theorem next_three_product (p q s : ℂ[X]) (a b c r k : ℕ)
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) (hs : s.natDegree ≤ c) :
    nextAt (p*q^r*s^k) (a+r*b+k*c)=
      nextAt p a*(q.coeff b)^r*(s.coeff c)^k+
      p.coeff a*((r : ℂ)*(q.coeff b)^(r-1)*nextAt q b)*(s.coeff c)^k+
      p.coeff a*(q.coeff b)^r*((k : ℂ)*(s.coeff c)^(k-1)*nextAt s c) := by
  have hqr : (q^r).natDegree ≤ r*b := natDegree_pow_le.trans (Nat.mul_le_mul_left r hq)
  have hsk : (s^k).natDegree ≤ k*c := natDegree_pow_le.trans (Nat.mul_le_mul_left k hs)
  rw [nextAt_mul (natDegree_mul_le.trans (Nat.add_le_add hp hqr)) hsk,
    nextAt_mul hp hqr,coeff_mul_add_eq_of_natDegree_le hp hqr,
    coeff_pow_of_natDegree_le hq,coeff_pow_of_natDegree_le hs,nextAt_pow q b r hq,nextAt_pow s c k hs]
  ring

#print axioms next_three_product

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
