module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Gaussian
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

open Polynomial

/-- An integer upper bound for the complex modulus. -/
def gaussianMass (a : GaussianInt) : ℕ := a.re.natAbs + a.im.natAbs

private theorem gaussianMass_add (a b : GaussianInt) :
    gaussianMass (a+b) ≤ gaussianMass a + gaussianMass b := by
  have hr := Int.natAbs_add_le a.re b.re
  have hi := Int.natAbs_add_le a.im b.im
  change (a.re+b.re).natAbs + (a.im+b.im).natAbs ≤ _
  unfold gaussianMass
  omega

theorem gaussianMass_mul (a b : GaussianInt) :
    gaussianMass (a*b) ≤ gaussianMass a * gaussianMass b := by
  have hr := Int.natAbs_sub_le (a.re*b.re) (a.im*b.im)
  have hi := Int.natAbs_add_le (a.re*b.im) (a.im*b.re)
  simp only [Int.natAbs_mul] at hr hi
  have hre : (a*b).re = a.re*b.re-a.im*b.im := by simp [Zsqrtd.re_mul]; ring
  have him : (a*b).im = a.re*b.im+a.im*b.re := rfl
  simp only [gaussianMass, hre, him]
  nlinarith

/-- Coefficient l1 bound used only for the a priori slot-width proof. -/
noncomputable def polynomialMass (p : Polynomial GaussianInt) : ℕ :=
  ∑ i ∈ p.support, gaussianMass (p.coeff i)

private theorem gaussianMass_zero : gaussianMass 0 = 0 := rfl

 theorem polynomialMass_monomial (i : ℕ) (c : GaussianInt) :
    polynomialMass (monomial i c) = gaussianMass c := by
  classical
  by_cases h : c = 0
  · simp [h, polynomialMass, gaussianMass_zero]
  · simp [polynomialMass, Polynomial.support_monomial, h]

 theorem polynomialMass_add (p q : Polynomial GaussianInt) :
    polynomialMass (p+q) ≤ polynomialMass p + polynomialMass q := by
  classical
  have hzero (r : Polynomial GaussianInt) (i : ℕ) (hi : i ∉ r.support) : r.coeff i = 0 := by
    simpa only [Polynomial.mem_support_iff, not_not] using hi
  have hp : ∑ i ∈ p.support ∪ q.support, gaussianMass (p.coeff i) = polynomialMass p := by
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro i _ hi
    simp [hzero p i hi, gaussianMass_zero]
  have hq : ∑ i ∈ p.support ∪ q.support, gaussianMass (q.coeff i) = polynomialMass q := by
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    simp [hzero q i hi, gaussianMass_zero]
  have hpq : polynomialMass (p+q) = ∑ i ∈ p.support ∪ q.support, gaussianMass ((p+q).coeff i) := by
    apply Finset.sum_subset Polynomial.support_add
    intro i _ hi
    rw [hzero (p+q) i hi, gaussianMass_zero]
  rw [hpq]
  calc
    _ ≤ ∑ i ∈ p.support ∪ q.support, (gaussianMass (p.coeff i)+gaussianMass (q.coeff i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Polynomial.coeff_add]
      exact gaussianMass_add _ _
    _ = _ := by rw [Finset.sum_add_distrib, hp, hq]

 theorem polynomialMass_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial GaussianInt) :
    polynomialMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomialMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialMass]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (polynomialMass_add _ _).trans (Nat.add_le_add_left ih _)

 theorem polynomialMass_mul (p q : Polynomial GaussianInt) :
    polynomialMass (p*q) ≤ polynomialMass p * polynomialMass q := by
  classical
  have hexp : p*q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      monomial (i+j) (p.coeff i*q.coeff j) := by
    calc
      p*q = (p.sum fun i c => monomial i c)*(q.sum fun j c => monomial j c) :=
        congrArg₂ (fun a b : Polynomial GaussianInt => a*b)
          (Polynomial.sum_monomial_eq p).symm (Polynomial.sum_monomial_eq q).symm
      _ = _ := by
        simp only [Polynomial.sum, Finset.sum_mul, Finset.mul_sum, Polynomial.monomial_mul_monomial]
        rw [Finset.sum_comm]
  rw [hexp]
  calc
    _ ≤ ∑ i ∈ p.support, polynomialMass (∑ j ∈ q.support, monomial (i+j) (p.coeff i*q.coeff j)) :=
      polynomialMass_sum _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, gaussianMass (p.coeff i)*gaussianMass (q.coeff j) := by
      apply Finset.sum_le_sum
      intro i _
      exact (polynomialMass_sum _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [polynomialMass_monomial]; exact gaussianMass_mul _ _)
    _ = polynomialMass p * polynomialMass q := by
      unfold polynomialMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

 theorem coefficientMass_le (p : Polynomial GaussianInt) (i : ℕ) :
    gaussianMass (p.coeff i) ≤ polynomialMass p := by
  classical
  by_cases h : p.coeff i=0
  · simp [h, gaussianMass_zero]
  · unfold polynomialMass
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (gaussianMass (p.coeff j))) (Polynomial.mem_support_iff.mpr h)

 theorem coefficient_guard_of_mass (w : ℕ) (p : Polynomial GaussianInt)
    (h : polynomialMass p < 2^w) :
    ∀ i, |(p.coeff i).re| < (2^w : ℕ) ∧ |(p.coeff i).im| < (2^w : ℕ) := by
  intro i
  have hi := (coefficientMass_le p i).trans_lt h
  unfold gaussianMass at hi
  have hr : (p.coeff i).re.natAbs < 2^w := by omega
  have him : (p.coeff i).im.natAbs < 2^w := by omega
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact ⟨by exact_mod_cast hr, by exact_mod_cast him⟩

end CatalanCore.Uniform.Decay.Machine.Fast.Packing


