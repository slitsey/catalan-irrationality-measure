module

public import CatalanCore.GNV.GSeedModel
public import CatalanCore.GNV.Witness.Degree

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric CatalanCore.Uniform

variable {P : Parameters} {p : ℕ} [hp : Fact p.Prime]

/-- A rational equal (in `ℚ_[p]`) to a `p`-adic unit has numerator and denominator prime to `p`. -/
theorem rat_num_den_of_unit (q : ℚ) (u : ℤ_[p]ˣ)
    (h : algebraMap ℤ_[p] ℚ_[p] (u : ℤ_[p]) = algebraMap ℚ ℚ_[p] q) :
    ¬ (p : ℤ) ∣ q.num ∧ ¬ (p : ℤ) ∣ (q.den : ℤ) := by
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have h1 : (q.num : ℤ_[p]) = (u : ℤ_[p]) * (q.den : ℤ_[p]) := by
    apply hinj
    rw [map_intCast, map_mul, map_natCast, h]
    have e := congrArg (algebraMap ℚ ℚ_[p]) (Rat.mul_den_eq_num q)
    rw [map_mul, map_natCast, map_intCast] at e
    exact e.symm
  have h2 : (q.num : ZMod p) = PadicInt.toZMod (p := p) u * (q.den : ZMod p) := by
    have e := congrArg (PadicInt.toZMod (p := p)) h1
    simpa [map_mul, map_intCast, map_natCast] using e
  have hu : IsUnit (PadicInt.toZMod (p := p) u) := u.isUnit.map _
  have hiff : (q.num : ZMod p) = 0 ↔ (q.den : ZMod p) = 0 := by
    rw [h2]
    exact ⟨fun h => hu.mul_right_eq_zero.mp h, fun h => by rw [h, mul_zero]⟩
  have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  have hboth : p ∣ q.num.natAbs → p ∣ q.den → False := by
    intro h1 h2
    have := Nat.dvd_gcd h1 h2
    rw [hcop] at this
    have := Nat.le_of_dvd one_pos this
    have := hp.out.two_le
    omega
  constructor
  · intro hd
    have h0 : (q.num : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    have hd2 : p ∣ q.den := (ZMod.natCast_eq_zero_iff _ _).mp (hiff.mp h0)
    exact hboth (Int.natCast_dvd.mp hd) hd2
  · intro hd
    have hd' : p ∣ q.den := Int.natCast_dvd_natCast.mp hd
    have h0 : (q.den : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
    have hn : (q.num : ZMod p) = 0 := hiff.mpr h0
    exact hboth (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn)) hd'

/-- The degree-`d` coefficient of the residue seed being nonzero forces the degree of `f_σ` to be
exactly `d` (given `deg ≤ d`) and its leading coefficient to be a `p`-adic unit
(numerator and denominator prime to `p`). -/
theorem gSeed_lead_of_residue (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (σ : ℤ) (d : ℕ)
    (hd : (gSeed P σ).natDegree ≤ d)
    (hres : (resSeed P p (σ : ZMod p)).coeff d ≠ 0) :
    (gSeed P σ).natDegree = d ∧ ¬ (p : ℤ) ∣ (gSeed P σ).leadingCoeff.num ∧
      ¬ (p : ℤ) ∣ ((gSeed P σ).leadingCoeff.den : ℤ) := by
  have hP := seedZp_map_padic hp2 hH σ
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hdegZ : (seedZp P p σ).natDegree = (gSeed P σ).natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hP,
      natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective]
  have hcz : PadicInt.toZMod ((seedZp P p σ).coeff d) ≠ 0 := by
    have h := seedZp_map_residue hp2 hH σ
    rw [← coeff_map, h]
    exact hres
  have hunit := padicInt_isUnit_of_residue_ne_zero hcz
  have hne : (seedZp P p σ).coeff d ≠ 0 := hunit.ne_zero
  have hdeg : (gSeed P σ).natDegree = d :=
    le_antisymm hd ((le_natDegree_of_ne_zero hne).trans hdegZ.le)
  refine ⟨hdeg, ?_⟩
  have hlc : algebraMap ℤ_[p] ℚ_[p] ((seedZp P p σ).coeff d) =
      algebraMap ℚ ℚ_[p] (gSeed P σ).leadingCoeff := by
    have h := congrArg (fun f => f.coeff d) hP
    simp only [coeff_map] at h
    rw [leadingCoeff, hdeg]
    exact h
  exact rat_num_den_of_unit _ hunit.unit (by rw [hunit.unit_spec]; exact hlc)

/-- The leading-coefficient hypotheses at the top degree `n₀ - g₀` (`211` for `G239`),
from the nonvanishing of that coefficient of the residue seed. -/
theorem gSeed_lead_of_residue_n0 (hP : Admissible P) (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) {σ : ℤ}
    (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1)
    (hres : (resSeed P p (σ : ZMod p)).coeff (P.n0 - P.g0) ≠ 0) :
    (gSeed P σ).natDegree = P.n0 - P.g0 ∧ ¬ (p : ℤ) ∣ (gSeed P σ).leadingCoeff.num ∧
      ¬ (p : ℤ) ∣ ((gSeed P σ).leadingCoeff.den : ℤ) :=
  gSeed_lead_of_residue hp2 hH σ _ (gSeed_natDegree_le hP hσ) hres

#print axioms gSeed_natDegree_le
#print axioms gSeed_lead_of_residue_n0

end CatalanCore.GNV
