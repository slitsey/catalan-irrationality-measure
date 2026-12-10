module

public import CatalanCore.GNV.GNVWindow
public import CatalanCore.GNV.Witness.Model

@[expose] public section

namespace CatalanCore.GNV.Witness

open Polynomial CatalanMeasure.Parametric CatalanCore.Uniform

/-- The unconditional G239 window theorem, from the outputs of the witness pipeline:
* `hdeg`, `hnum`, `hden`: the seed degree (`211`) and the leading-unit facts at `1429`
  (agent W1: `Witness/Degree`, `Witness/Lead`);
* `hbind0/1/2`: the per-seed bindings `resSeed g239 1429 σ = stored σ`;
* `hbez1`, `hbez2`: the two joint Bézout identities on the stored product.
No other hypotheses: the common integral model is built here. -/
theorem g239_nvWindow_of_stored
    (hdeg : ∀ i, (gSeeds g239 i).natDegree = 211)
    (hnum : ∀ i, ¬ (1429 : ℤ) ∣ (gSeeds g239 i).leadingCoeff.num)
    (hden : ∀ i, ¬ (1429 : ℤ) ∣ ((gSeeds g239 i).leadingCoeff.den : ℤ))
    (stored : Fin 3 → (ZMod 1429)[X])
    (hbind0 : resSeed g239 1429 (0 : ZMod 1429) = stored 0)
    (hbind1 : resSeed g239 1429 (1 : ZMod 1429) = stored 1)
    (hbind2 : resSeed g239 1429 (-1 : ZMod 1429) = stored 2)
    (hbez1 : ∃ a b : (ZMod 1429)[X], a * ∏ i, stored i + b * (∏ i, stored i).derivative = 1)
    (hbez2 : ∃ c d : (ZMod 1429)[X], c * ∏ i, stored i + d * (X ^ 1429 - X) = 1)
    {μ lo hi : ℝ} (hlo : 0 < lo) (hband : lo < hi) :
    NVWindow g239Family id μ lo hi := by
  have hH : g239.H 1 ≤ 1429 := by decide
  have hp2 : (1429 : ℕ) ≠ 2 := by norm_num
  have hnum' : ∀ i, ¬ ((1429 : ℕ) : ℤ) ∣ (gSeed g239 (sigmaOf i)).leadingCoeff.num := fun i => by
    rw [← gSeeds_eq]; exact_mod_cast hnum i
  have hden' : ∀ i, ¬ ((1429 : ℕ) : ℤ) ∣ ((gSeed g239 (sigmaOf i)).leadingCoeff.den : ℤ) :=
    fun i => by rw [← gSeeds_eq]; exact_mod_cast hden i
  have hne : ∀ i, gSeeds g239 i ≠ 0 := by
    intro i h0
    have := hnum i
    rw [h0] at this
    simp at this
  have hint : ∀ i k,
      (gSeeds g239 i * C (gSeeds g239 i).leadingCoeff⁻¹).coeff k ∈
        CatalanCore.Krisman.PrimeDilation.Carry.Zl 1429 := by
    intro i k
    rw [gSeeds_eq]
    exact gSeed_normalised_coeff_mem_Zl hp2 hH (sigmaOf i) (hnum' i) (hden' i) k
  obtain ⟨m, g, hmp, hmon, -, hg⟩ :=
    exists_common_unit_model (p := 1429) (gSeeds g239) hne hint
  have hm0 : (m : ZMod 1429) ≠ 0 := fun h =>
    hmp (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd m 1429).mp h)
  have hbind : ∀ i, resSeed g239 1429 ((sigmaOf i : ℤ) : ZMod 1429) = stored i := by
    intro i
    fin_cases i
    · simpa [sigmaOf] using hbind0
    · simpa [sigmaOf] using hbind1
    · simpa [sigmaOf] using hbind2
  have hseed : ∀ i, ∃ c : ZMod 1429, c ≠ 0 ∧
      (g i).map (Int.castRingHom (ZMod 1429)) = C c * scaleX (m : ZMod 1429)⁻¹ (stored i) := by
    intro i
    obtain ⟨u, hu⟩ := seed_model hp2 hH (sigmaOf i) (hnum' i) (hden' i) (g i) m hm0
      (by rw [← gSeeds_eq]; exact hg i)
    have := model_mod_eq u.ne_zero hm0 ((hbind i).symm.trans hu)
    exact ⟨(u : ZMod 1429)⁻¹, inv_ne_zero u.ne_zero, this⟩
  choose c hc hcs using hseed
  have hprod : ∏ i, (g i).map (Int.castRingHom (ZMod 1429)) =
      C (∏ i, c i) * scaleX (m : ZMod 1429)⁻¹ (∏ i, stored i) := by
    simp_rw [hcs]
    rw [Finset.prod_mul_distrib, ← scaleX_prod _ Finset.univ stored, map_prod]
  have hk : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hc i)
  have hb1 : ∃ a b : (ZMod 1429)[X], a * ∏ i, (g i).map (Int.castRingHom (ZMod 1429)) +
      b * (∏ i, (g i).map (Int.castRingHom (ZMod 1429))).derivative = 1 := by
    rw [hprod]
    exact bezout_deriv_C_mul hk (bezout_deriv_scale (inv_ne_zero hm0) hbez1)
  have hb2 : ∃ c d : (ZMod 1429)[X], c * ∏ i, (g i).map (Int.castRingHom (ZMod 1429)) +
      d * (X ^ 1429 - X) = 1 := by
    rw [hprod]
    exact bezout_frob_C_mul hk (bezout_frob_scale hbez2)
  exact g239_nvWindow hdeg (fun _ => m) g (fun _ => fun h => hmp (h ▸ dvd_zero _)) hg hmon
    (fun i => (g i).map (Int.castRingHom (ZMod 1429))) ⟨fun i => rfl, hb1, hb2⟩ hlo hband

#print axioms g239_nvWindow_of_stored

end CatalanCore.GNV.Witness
