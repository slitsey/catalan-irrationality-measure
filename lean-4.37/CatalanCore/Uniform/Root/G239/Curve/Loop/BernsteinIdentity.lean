module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Bernstein

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Polynomial
open scoped BigOperators

/-- The binomial moments of the Bernstein basis give every monomial, in any commutative ring. -/
theorem bernstein_monomial_weighted {R : Type*} [CommRing R] (N j : ℕ) (hj : j≤N) :
    (∑ i ∈ Finset.range (N+1), C ((Nat.choose i j:ℕ):R)*bernsteinPolynomial R N i)=
      C ((Nat.choose N j:ℕ):R)*X^j := by
  let f : ℕ → R[X] := fun i => C ((Nat.choose i j:ℕ):R)*bernsteinPolynomial R N i
  have hzero : ∑ i ∈ Finset.range j, f i=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [f,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  have hterm (k : ℕ) : f (j+k)=
      (C ((Nat.choose N j:ℕ):R)*X^j)*bernsteinPolynomial R (N-j) k := by
    have hc := Nat.choose_mul (n:=N) (k:=j+k) (s:=j) (by omega)
    have hc' : ((Nat.choose (j+k) j:ℕ):R[X])*((Nat.choose N (j+k):ℕ):R[X])=
        ((Nat.choose N j:ℕ):R[X])*((Nat.choose (N-j) k:ℕ):R[X]) := by
      have hn : Nat.choose (j+k) j*Nat.choose N (j+k)=Nat.choose N j*Nat.choose (N-j) k := by
        simpa only [Nat.add_sub_cancel_left,Nat.mul_comm] using hc
      simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n:R[X])) hn
    dsimp [f]
    simp only [bernsteinPolynomial,map_natCast]
    rw [show N-(j+k)=N-j-k by omega,pow_add]
    linear_combination (X^j*X^k*(1-X)^(N-j-k))*hc'
  change (∑ i ∈ Finset.range (N+1), f i)=_
  rw [show N+1=j+(N-j+1) by omega,Finset.sum_range_add,hzero,zero_add]
  simp_rw [hterm]
  rw [← Finset.mul_sum,bernsteinPolynomial.sum,mul_one]

#print axioms bernstein_monomial_weighted
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
