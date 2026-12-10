module

public import CatalanCore.GNV.GSeeds

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric CatalanCore.Uniform

variable {P : Parameters} {p : ℕ} [hp : Fact p.Prime]

/-- The leading coefficient of the `p`-adic seed is a unit, and the degree is that of `f_σ`. -/
theorem seedZp_lead (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (σ : ℤ)
    (hnum : ¬ (p : ℤ) ∣ (gSeed P σ).leadingCoeff.num)
    (hden : ¬ (p : ℤ) ∣ ((gSeed P σ).leadingCoeff.den : ℤ)) :
    (seedZp P p σ).natDegree = (gSeed P σ).natDegree ∧ IsUnit (seedZp P p σ).leadingCoeff := by
  have hP := seedZp_map_padic hp2 hH σ
  have hinj : Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hdeg : (seedZp P p σ).natDegree = (gSeed P σ).natDegree := by
    rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective]
  refine ⟨hdeg, ?_⟩
  obtain ⟨u, hu⟩ := rational_map_eq_padicInt_unit (gSeed P σ).leadingCoeff hnum hden
  have hlc : algebraMap ℤ_[p] ℚ_[p] (seedZp P p σ).leadingCoeff =
      algebraMap ℚ ℚ_[p] (gSeed P σ).leadingCoeff := by
    have h := congrArg leadingCoeff hP
    rwa [leadingCoeff_map_of_injective hinj,
      leadingCoeff_map_of_injective (algebraMap ℚ ℚ_[p]).injective] at h
  have : (seedZp P p σ).leadingCoeff = (u : ℤ_[p]) := hinj (hlc.trans hu.symm)
  rw [this]
  exact u.isUnit

/-- The residue seed is a unit times the monic integral model at a unit scale. -/
theorem seed_model (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (σ : ℤ)
    (hnum : ¬ (p : ℤ) ∣ (gSeed P σ).leadingCoeff.num)
    (hden : ¬ (p : ℤ) ∣ ((gSeed P σ).leadingCoeff.den : ℤ))
    (g : ℤ[X]) (m : ℤ) (hm : (m : ZMod p) ≠ 0)
    (hg : g.map (Int.castRingHom ℚ) =
      (gSeed P σ * C (gSeed P σ).leadingCoeff⁻¹).scaleRoots (m : ℚ)) :
    ∃ u : (ZMod p)ˣ, resSeed P p (σ : ZMod p) =
      C (u : ZMod p) * (g.map (Int.castRingHom (ZMod p))).comp (C (m : ZMod p) * X) := by
  obtain ⟨hdeg, hL⟩ := seedZp_lead hp2 hH σ hnum hden
  have hmodel := seed_residue_comp_integral_model (gSeed P σ) (seedZp P p σ) g m
    (seedZp_map_padic hp2 hH σ) hg hL hm
  rw [← seedZp_map_residue hp2 hH σ, hmodel]
  have hne : PadicInt.toZMod (seedZp P p σ).leadingCoeff /
      (m : ZMod p) ^ (seedZp P p σ).natDegree ≠ 0 :=
    div_ne_zero (hL.map PadicInt.toZMod).ne_zero (pow_ne_zero _ hm)
  exact ⟨Units.mk0 _ hne, rfl⟩

/-- Exact degree of the residue seed (and a nonzero leading coefficient). -/
theorem resSeed_natDegree (hp2 : p ≠ 2) (hH : P.H 1 ≤ p) (σ : ℤ)
    (hnum : ¬ (p : ℤ) ∣ (gSeed P σ).leadingCoeff.num)
    (hden : ¬ (p : ℤ) ∣ ((gSeed P σ).leadingCoeff.den : ℤ)) :
    (resSeed P p (σ : ZMod p)).natDegree = (gSeed P σ).natDegree ∧
      resSeed P p (σ : ZMod p) ≠ 0 := by
  obtain ⟨hdeg, hL⟩ := seedZp_lead hp2 hH σ hnum hden
  rw [← seedZp_map_residue hp2 hH σ]
  have hne : PadicInt.toZMod (seedZp P p σ).leadingCoeff ≠ 0 := (hL.map PadicInt.toZMod).ne_zero
  have hd : ((seedZp P p σ).map PadicInt.toZMod).natDegree = (seedZp P p σ).natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hne
  refine ⟨hd.trans hdeg, ?_⟩
  intro hz
  have : ((seedZp P p σ).map PadicInt.toZMod).coeff (seedZp P p σ).natDegree ≠ 0 := by
    rw [coeff_map]; exact hne
  exact this (by rw [hz]; simp)

end CatalanCore.GNV
