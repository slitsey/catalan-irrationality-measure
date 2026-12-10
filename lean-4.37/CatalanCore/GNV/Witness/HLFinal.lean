module

public import CatalanCore.GNV.Witness.Assembly
public import CatalanCore.GNV.Witness.Degree
public import CatalanCore.GNV.Witness.Lead
public import CatalanCore.GNV.Witness.JointRoot
public import CatalanCore.GNV.Witness.JointDeriv
public import CatalanCore.GNV.Witness.SeedMinusFinal
public import CatalanCore.GNV.Witness.HLSeed0
public import CatalanCore.GNV.Witness.HBSeed0
public import CatalanCore.GNV.Witness.HLSeedMinus
public import CatalanCore.GNV.Witness.HBSeedMinus
public import CatalanCore.GNV.Witness.HLSeedPlus
public import CatalanCore.GNV.Witness.HBSeedPlus

/-!
# The unconditional G239 window theorem

`g239_nvWindow_final`: no hypotheses beyond the window `0 < lo < hi`.  The three seed bindings
come from the seed certificates with the shared stage A rows (`hB`, `hL` discharged in `HB*`,
`HL*`), the degree and leading-unit facts from the stored `x^211` coefficients, and the two
Bézout identities from `JointRoot`/`JointDeriv`.
-/

@[expose] public section

namespace CatalanCore.GNV.Witness

open Polynomial CatalanMeasure.Parametric CatalanCore.Uniform CatalanCore.GNV

theorem g239_nvWindow_final {μ lo hi : ℝ} (hlo : 0 < lo) (hband : lo < hi) :
    NVWindow g239Family id μ lo hi := by
  have hH : g239.H 1 ≤ 1429 := by decide
  have hp2 : (1429 : ℕ) ≠ 2 := by norm_num
  have hb0 : resSeed g239 1429 (0 : ZMod 1429) = G239Stored.stored 0 :=
    Seed0.seed0_binding seed0_hB seed0_hL
  have hb1 : resSeed g239 1429 (1 : ZMod 1429) = G239Stored.stored 1 :=
    SeedPlus.resSeed_plus seedPlus_hB seedPlus_hL
  have hb2 : resSeed g239 1429 (-1 : ZMod 1429) = G239Stored.stored 2 :=
    SeedMinus.resSeed_minus seedMinus_hB seedMinus_hL
  have hlead : ∀ i : Fin 3, (gSeeds g239 i).natDegree = 211 ∧
      ¬ (1429 : ℤ) ∣ (gSeeds g239 i).leadingCoeff.num ∧
      ¬ (1429 : ℤ) ∣ ((gSeeds g239 i).leadingCoeff.den : ℤ) := by
    intro i
    have hn : g239.n0 - g239.g0 = 211 := by decide
    have hres : (resSeed g239 1429 ((sigmaOf i : ℤ) : ZMod 1429)).coeff (g239.n0 - g239.g0) ≠ 0 := by
      rw [hn]
      fin_cases i
      · simpa [sigmaOf, hb0] using G239Stored.stored_coeff_211_ne_zero 0
      · simpa [sigmaOf, hb1] using G239Stored.stored_coeff_211_ne_zero 1
      · simpa [sigmaOf, hb2] using G239Stored.stored_coeff_211_ne_zero 2
    have h := gSeed_lead_of_residue_n0 (P := g239) (p := 1429) g239_admissible hp2 hH
      (σ := sigmaOf i) (by fin_cases i <;> simp [sigmaOf]) hres
    rw [hn] at h
    rw [gSeeds_eq]
    exact_mod_cast h
  exact g239_nvWindow_of_stored (fun i => (hlead i).1) (fun i => (hlead i).2.1)
    (fun i => (hlead i).2.2) G239Stored.stored hb0 hb1 hb2
    G239Stored.stored_bezout_deriv G239Stored.stored_bezout_frob hlo hband

#print axioms g239_nvWindow_final

end CatalanCore.GNV.Witness
