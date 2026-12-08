module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.List.Dedup
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypePrimes
public import CatalanCore.Uniform.Content.Generic.UR.DensityTailSample

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL
open Filter
open scoped Topology

/-- CL04's conductor is positive for every descriptor. -/
theorem translatedConductor_pos (D : TranslatedArmDesign) : 0 < armConductor D := by
  unfold armConductor lownerArmConductor
  have h (xs : List ℚ) (q : ℕ) (hq : 0 < q) :
      0 < xs.foldl (fun acc s => acc.lcm s.den) q := by
    induction xs generalizing q with
    | nil => exact hq
    | cons x xs ih => exact ih (q.lcm x.den) (Nat.lcm_pos hq x.den_pos)
  exact h D.shifts 2 (by decide)

theorem translatedSpecialList_nodup (D : TranslatedArmDesign) :
    ((armConductor D).primeFactorsList.dedup).Nodup :=
  List.nodup_dedup _

theorem translatedSpecialList_toFinset (D : TranslatedArmDesign) :
    ((armConductor D).primeFactorsList.dedup).toFinset = (armConductor D).primeFactors := by
  simp only [List.toFinset_dedup,Nat.toFinset_factors]

theorem translatedSpecial_prime (D : TranslatedArmDesign) (p : ℕ)
    (hp : p ∈ (armConductor D).primeFactors) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem translatedConductor_special (D : TranslatedArmDesign) (p : ℕ)
    (hp : p.Prime) (hd : p ∣ armConductor D) : p ∈ (armConductor D).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp,hd,(translatedConductor_pos D).ne'⟩

/-- T6's fixed-prime score is the uniform native C04 integer price.
This is the chart-free moving-frame rate-zero route approved in C17. -/
noncomputable def translatedSpecialScore (D : TranslatedArmDesign) (n p : ℕ) : ℝ :=
  (translatedEntryPrice D n p : ℝ)

/-- The same logarithmic C04 estimate used by `armEntryPrice_rate_zero`,
at the descriptor's common height, is uniform over the complete family. -/
theorem translatedEntryPrice_rate_zero (D : TranslatedArmDesign) (p : ℕ) (hp : p.Prime) :
    Tendsto (fun n : ℕ => (translatedEntryPrice D n p : ℝ) / (n : ℝ)^2)
      atTop (𝓝 0) := by
  apply fixedPrime_rate_zero hp
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (cauchyEntryPrice_bounds (armModeEntryOrder D) (translatedPrimeEnd D)
    (translatedPrimeEnd D) n p (translatedPrimeEnd D * n)
    (translatedPrimeEnd_pos D) hn hp le_rfl).2.1

theorem translatedSpecialRate_tendsto (D : TranslatedArmDesign) (_ : D.Covers)
    (p : ℕ) (hp : p ∈ (armConductor D).primeFactors) :
    Tendsto (fun n : ℕ => translatedSpecialScore D n p / (n : ℝ)^2)
      atTop (𝓝 0) :=
  translatedEntryPrice_rate_zero D p (translatedSpecial_prime D p hp)

theorem translatedSpecial_below (D : TranslatedArmDesign) (hD : D.Covers) (k p : ℕ)
    (hp : p ∈ (armConductor D).primeFactors)
    (_ : (p : ℝ) ≤ (armScale D k : ℝ) * (translatedWindow D : ℝ)) :
    (translatedSpecialScore D (armScale D k) p : EReal) ≤
      valE (intValQ (translatedValuation D (armScale D k) p)) := by
  letI : Fact p.Prime := ⟨translatedSpecial_prime D p hp⟩
  have hn : 0 < armScale D k := Nat.mul_pos hD.1 (Nat.succ_pos k)
  simpa only [Function.comp_apply,valE_int,translatedSpecialScore] using
    valE_int_monotone (translatedEntryPrice_below D (armScale D k) p hn)

#print axioms translatedConductor_pos
#print axioms translatedSpecialList_nodup
#print axioms translatedSpecialList_toFinset
#print axioms translatedSpecial_prime
#print axioms translatedConductor_special
end CatalanCore.Uniform.Content.Generic.UR
