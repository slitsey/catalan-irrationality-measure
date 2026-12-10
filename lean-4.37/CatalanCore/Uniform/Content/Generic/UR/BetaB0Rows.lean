module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsL1b
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0RowsL2b

/-! # Beta B0 rows: domination of the pure `f2` rows (`BetaB0DomF2`)

Paper B0-CORRECTED-THEOREM §4.5, "Why the other atoms are dominated" (rank-tested and forced rows).
For `X, i, m` put `n = |X|`, `z = i + m`:

* `n + z ≥ d`: the value is `0` (BP2), at most `R₀`;
* `ℓ = d - n - z ≥ 1` and `ℓ + i ≥ 3`: below the pure covector row `f2 ∅ i m` and hence below a
  retained `R₀ … R₄` (`BetaB0RowsA`);
* `ℓ = 1`: `(i, m) = (0,false)` by `u ≤ 1/2`, the others by the retained `ε = 0` lines
  (`BetaB0RowsL1b`);
* `ℓ = 2`: `(0,false)` by `F_C` (spike and range witnesses), `(0,true)` by the case `ℓ + i = 3`
  (`BetaB0RowsL2`, `BetaB0RowsL2b`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0_domF2 : BetaB0DomF2 := by
  intro X i m d π σ I e hF hadm
  have hd : 4 ≤ d := hadm
  by_cases hge : d ≤ X.card + (i.val + betaB0B m)
  · rw [betaB0_f2_val_ge hF hd X i m hge]
    exact betaB0_zero_le_max d π σ I e
  · have ht : X.card + (i.val + betaB0B m) < d := by omega
    have hm : betaB0B m ≤ 1 := by cases m <;> simp [betaB0B]
    by_cases hA : 3 ≤ (d - (X.card + (i.val + betaB0B m))) + i.val
    · exact betaB0_domA hF hd X i m ht hA
    · have hi := i.isLt
      obtain ⟨iv, hiv⟩ := i
      interval_cases iv <;> cases m
      · -- (0, false)
        simp only [betaB0B] at ht hA ⊢
        by_cases h1 : X.card + 1 = d
        · exact betaB0_domL1_B hF hd X h1
        · exact betaB0_domL2_F hF hd X (by simp at ht hA; omega)
      · -- (0, true)
        simp only [betaB0B] at ht hA ⊢
        by_cases h1 : X.card + 2 = d
        · exact betaB0_domL1_C hF hd X h1
        · exact betaB0_domL2_G hF hd X (by simp at ht hA; omega)
      · -- (1, false)
        exact betaB0_domL1_D hF hd X (by simp [betaB0B] at ht hA; omega)
      · -- (1, true)
        exact betaB0_domL1_E hF hd X (by simp [betaB0B] at ht hA; omega)
      · exfalso; simp [betaB0B] at ht hA <;> omega
      · exfalso; simp [betaB0B] at ht hA <;> omega
      · exfalso; simp [betaB0B] at ht hA <;> omega
      · exfalso; simp [betaB0B] at ht hA <;> omega

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaB0_domF2
