module

public import CatalanCore.Uniform.Content.Generic.UR.GaussFieldInt
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerPrime

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open GaussField

/-- The rational prime is a uniformizer in the actual Gauss valuation ring. -/
theorem lownerLambda_gauss_uniformizer (p : ℕ) [hp : Fact p.Prime] (σ : Type*) :
    Irreducible (p : GaussInt p σ) := by
  let R := GaussInt p σ
  let K := GaussK p σ
  let v := gaussVal p σ
  let vM := gaussValM p σ
  let ϖ : R := p
  have hi : vM.Integers R := (Valuation.valuationSubring.integers vM)
  have hv (z : R) : IsUnit z ↔ v (algebraMap R K z) = 0 := hi.isUnit_iff_valuation_eq_one
  have hP : v (algebraMap R K ϖ) = 1 := lownerPrime_val hp.out (gaussVal_padicVal p σ)
  refine ⟨fun h => one_ne_zero (hP.symm.trans ((hv ϖ).mp h)), ?_⟩
  intro a b hab
  have hsum : v (algebraMap R K a) + v (algebraMap R K b) = 1 := by
    rw [← AddValuation.map_mul, ← map_mul, ← hab, hP]
  have hpos (z : R) (hn : v (algebraMap R K z) ≠ 0) :
      1 ≤ v (algebraMap R K z) := by
    have h0 := gaussInt_val_nonneg z
    generalize hval : v (algebraMap R K z) = w at h0 hn ⊢
    cases w using WithTop.recTopCoe with
    | top => exact le_top
    | coe k =>
      have hk : 0 ≤ k := by exact_mod_cast h0
      have hkn : k ≠ 0 := fun hz => hn (by simp [hz])
      exact_mod_cast (show 1 ≤ k by omega)
  by_contra! h
  have ha := hpos a (fun he => h.1 ((hv a).mpr he))
  have hb := hpos b (fun he => h.2 ((hv b).mpr he))
  have htwo : (2 : WithTop ℤ) ≤ 1 := by
    rw [← hsum]
    exact (show (1 : WithTop ℤ) + 1 = 2 by norm_num) ▸ add_le_add ha hb
  exact (not_le_of_gt (by norm_num : (1 : WithTop ℤ) < 2)) htwo

end CatalanCore.Uniform.Content.Generic.UR
