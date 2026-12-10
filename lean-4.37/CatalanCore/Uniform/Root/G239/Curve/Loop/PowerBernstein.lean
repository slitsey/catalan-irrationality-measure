module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.BernsteinRepresentation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.BernsteinCoefficientSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.NodeTaylor

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open Polynomial
open scoped BigOperators

theorem hornerPolynomial_eq_sum {R : Type*} [CommRing R] (cs : List R) :
    hornerPolynomial cs=∑ i ∈ Finset.range cs.length, C (cs.getD i 0)*X^i := by
  induction cs with
  | nil => simp [hornerPolynomial]
  | cons c cs ih =>
    simp only [hornerPolynomial,List.length_cons,Finset.sum_range_succ',List.getD_cons_zero,
      List.getD_cons_succ,pow_zero,mul_one]
    rw [ih,Finset.mul_sum]
    conv_rhs => rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring

noncomputable def realPowerPolynomial (as : List ℤ) : ℝ[X] :=
  (hornerPolynomial (as.map (Int.castRingHom ℝ))).comp (C 2*X)

theorem realPowerPolynomial_eq_sum (as : List ℤ) :
    realPowerPolynomial as=∑ j ∈ Finset.range as.length, C ((as.getD j 0:ℝ)*2^j)*X^j := by
  rw [realPowerPolynomial,hornerPolynomial_eq_sum]
  simp only [List.length_map,sum_comp,mul_comp,C_comp,pow_comp,X_comp,mul_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hget : (as.map (Int.castRingHom ℝ)).getD j 0=(as.getD j 0:ℝ) := by
    simpa using List.getD_map as 0 (Int.castRingHom ℝ) (n:=j)
  rw [hget,← mul_assoc,← map_pow,← map_mul]

theorem realPowerPolynomial_bernstein (as : List ℤ) (N D : ℕ) (hN : as.length≤N+1) (hD : 0<D)
    (hdiv : ∀ j∈Finset.range as.length, Nat.choose N j ∣ D) :
    realPowerPolynomial as=∑ i ∈ Finset.range (N+1),
      C ((bernsteinInteger as (binomialRow i (min as.length (i+1)) 0 1)
        ((binomialRow N as.length 0 1).map (fun d => D/d)):ℝ)/(D:ℝ))*bernsteinPolynomial ℝ N i := by
  let a := fun j : ℕ => (as.getD j 0:ℝ)*2^j
  have hzero (j : ℕ) (hj : as.length≤j) : (as.getD j 0:ℝ)*2^j=0 := by
    simp only [a,List.getD_eq_default _ _ hj,Int.cast_zero,zero_mul]
  have hsum : realPowerPolynomial as=∑ j ∈ Finset.range (N+1), C (a j)*X^j := by
    rw [realPowerPolynomial_eq_sum]
    apply Finset.sum_subset (Finset.range_mono hN)
    intro j hj hjnot
    rw [hzero j (Nat.le_of_not_gt (by simpa using hjnot)),map_zero,zero_mul]
  rw [hsum,bernstein_power_representation]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun b : ℝ => C b*bernsteinPolynomial ℝ N i)
  rw [bernsteinInteger_div_denominator as N i D hN hD hdiv]
  symm
  apply Finset.sum_subset (Finset.range_mono hN)
  intro j hj hjnot
  rw [hzero j (Nat.le_of_not_gt (by simpa using hjnot)),zero_mul,zero_div]

theorem realPowerPolynomial_lower (as : List ℤ) (N D m : ℕ) (hN : as.length≤N+1) (hD : 0<D)
    (hdiv : ∀ j∈Finset.range as.length, Nat.choose N j ∣ D)
    (hcoef : ∀ i∈Finset.range (N+1), ((m*D:ℕ):ℤ)≤
      bernsteinInteger as (binomialRow i (min as.length (i+1)) 0 1)
        ((binomialRow N as.length 0 1).map (fun d => D/d))) :
    ∀ s∈Set.Icc (0:ℝ) 1, (m:ℝ)≤(realPowerPolynomial as).eval s := by
  apply polynomial_lower_of_bernstein _ N _ m (realPowerPolynomial_bernstein as N D hN hD hdiv)
  intro i hi
  apply (le_div_iff₀ (by exact_mod_cast hD : (0:ℝ)<D)).2
  exact_mod_cast hcoef i hi

#print axioms realPowerPolynomial_lower
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
