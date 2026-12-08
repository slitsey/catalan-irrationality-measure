module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.RepeatedPoles
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Polynomial Complex Set CoverAux
open scoped BigOperators

noncomputable def distinctPoles (d : Data) : Finset ℝ := d.P.roots.toFinset
noncomputable def simplePolePolynomial (d : Data) : Polynomial ℝ := ∏r∈distinctPoles d,(X-C r)
noncomputable def poleCancellation (d : Data) : Polynomial ℝ :=
  ∏r∈distinctPoles d,(X-C r)^(2*d.P.rootMultiplicity r-1)
noncomputable def canceledCritical (d : Data) : Polynomial ℝ := reducedCritical d /ₘ poleCancellation d

 theorem data_poles_monic (d : Data) : d.P.Monic := by
  unfold Data.P poles
  apply Monic.mul monic_X
  have hh (hs : List (ℝ×ℕ)) : Monic ((hs.map fun h=>(X-C h.1)^h.2).prod) := by
    induction hs with
    | nil => simpa using (monic_one : Monic (1 : Polynomial ℝ))
    | cons h hs ih => simpa only [List.map_cons,List.prod_cons] using ((monic_X_sub_C h.1).pow h.2).mul ih
  exact hh d.heads

 theorem data_poles_splits (d : Data) : d.P.Splits := by
  unfold Data.P poles
  apply Splits.mul Splits.X
  apply Splits.listProd
  intro p hp
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hp
  exact (Splits.X_sub_C h.1).pow h.2

 theorem pole_root_multiplicity_pos (d : Data) {r : ℝ} (hr : r∈distinctPoles d) : 0<d.P.rootMultiplicity r :=
  (rootMultiplicity_pos (data_poles_monic d).ne_zero).mpr
    (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr))

 theorem poleCancellation_monic (d : Data) : (poleCancellation d).Monic :=
  monic_prod_of_monic _ _ (fun r hr=>(monic_X_sub_C r).pow _)

 theorem poleCancellation_product (d : Data) : poleCancellation d*simplePolePolynomial d=d.P^2 := by
  classical
  have hP : d.P=∏r∈distinctPoles d,(X-C r)^d.P.rootMultiplicity r := by
    exact ((data_poles_splits d).eq_prod_roots_of_monic (data_poles_monic d)).trans
      (by simpa only [distinctPoles] using (prod_multiset_root_eq_finset_root (p := d.P)))
  calc
    poleCancellation d*simplePolePolynomial d=
        ∏r∈distinctPoles d,(X-C r)^(2*d.P.rootMultiplicity r) := by
      unfold poleCancellation simplePolePolynomial
      rw [←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r hr
      rw [←pow_succ]
      congr 1
      have hp := pole_root_multiplicity_pos d hr
      omega
    _ = (∏r∈distinctPoles d,(X-C r)^d.P.rootMultiplicity r)^2 := by
      rw [←Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro r hr
      rw [←pow_mul,Nat.mul_comm]
    _ = d.P^2 := congrArg (fun p : Polynomial ℝ=>p^2) hP.symm

 theorem poleCancellation_divides (d : Data) (h : d.Admissible) : poleCancellation d∣reducedCritical d := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro r hr s hs hne
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  · intro r hr
    apply repeated_pole_divides d h r _ (pole_root_multiplicity_pos d hr)
    have hp := pow_dvd_pow_of_dvd (d.P.pow_rootMultiplicity_dvd r) 2
    have he : (X-C r)^(2*d.P.rootMultiplicity r)∣d.P^2 := by
      simpa only [←pow_mul,Nat.mul_comm] using hp
    simpa only [Data.E,mul_assoc] using he.mul_right ((X-C 1)*(X-C d.e))

 theorem canceledCritical_identity (d : Data) (h : d.Admissible) :
    poleCancellation d*canceledCritical d=reducedCritical d := by
  have he := modByMonic_add_div (reducedCritical d) (poleCancellation d)
  have hz := (modByMonic_eq_zero_iff_dvd (poleCancellation_monic d)).mpr (poleCancellation_divides d h)
  simpa only [hz,zero_add,canceledCritical] using he

 theorem canceled_denominator_identity (d : Data) :
    d.E=poleCancellation d*(simplePolePolynomial d*(X-C 1)*(X-C d.e)) := by
  rw [Data.E,←poleCancellation_product]
  ring

#print axioms canceledCritical_identity
#print axioms canceled_denominator_identity
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
