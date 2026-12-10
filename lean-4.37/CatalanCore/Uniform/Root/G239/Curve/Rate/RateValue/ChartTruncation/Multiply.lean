module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Source

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial

theorem coeff_mul_below_top {f g : ℂ[X]} {n m : ℕ}
    (hf : f.natDegree ≤ n+1) (hg : g.natDegree ≤ m+1) :
    (f*g).coeff (n+m+1)=f.coeff (n+1)*g.coeff m+f.coeff n*g.coeff (m+1) := by
  rw [coeff_mul]
  let S : Finset (ℕ × ℕ) := {(n+1,m),(n,m+1)}
  have hsub : S ⊆ Finset.HasAntidiagonal.antidiagonal (n+m+1) := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [Finset.HasAntidiagonal.mem_antidiagonal] <;> omega
  have he : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+m+1), f.coeff p.1*g.coeff p.2)=
      ∑ p ∈ S, f.coeff p.1*g.coeff p.2 := by
    symm
    apply Finset.sum_subset hsub
    intro p hp hn
    obtain ⟨a,b⟩ := p
    have hab : a+b=n+m+1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hn' : ¬(a=n+1 ∧ b=m) ∧ ¬(a=n ∧ b=m+1) := by
      simpa only [S,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,not_or] using hn
    have hout : n+1<a ∨ m+1<b := by omega
    rcases hout with hna|hmb
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hna),zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hmb),mul_zero]
  rw [he]
  simp [S,Prod.mk.injEq]

theorem linear_power_degree (a : ℂ) (n : ℕ) : ((X+C a)^n).natDegree=n := by
  rw [(monic_X_add_C a).natDegree_pow,natDegree_X_add_C,mul_one]

theorem linear_power_top (a : ℂ) (n : ℕ) : ((X+C a)^n).coeff n=1 := by
  have hh := coeff_pow_of_natDegree_le (p := X+C a) (n := 1) (m := n)
    (by simp : (X+C a : ℂ[X]).natDegree ≤ 1)
  simpa using hh

theorem linear_power_next (a : ℂ) (n : ℕ) (hn : 0<n) :
    ((X+C a)^n).coeff (n-1)=(n : ℂ)*a := by
  have hh := (monic_X_add_C a).nextCoeff_pow n
  rw [nextCoeff_of_natDegree_pos (p := (X+C a)^n) (by rw [linear_power_degree]; exact hn),linear_power_degree] at hh
  have hb : (X+C a : ℂ[X]).nextCoeff=a := by
    rw [nextCoeff_of_natDegree_pos (p := X+C a) (by simp)]
    simp
  simpa only [hb,nsmul_eq_mul] using hh

#print axioms coeff_mul_below_top

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
