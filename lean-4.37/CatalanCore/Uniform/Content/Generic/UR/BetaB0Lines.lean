module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LineCases
public import CatalanCore.Uniform.Content.Generic.UR.BetaB0LineFibre

/-! # Beta B0: domination of the combined lines (`BetaB0DomLine`)

Paper: B0-CORRECTED-THEOREM, "Why the other atoms are dominated" with the repairs of the audit.
A line `(ε, X, J, j)` with pivot at plus position `m` has the closed value
`K_n - [ε = 0]/2 - (e₀+e₁+e₂ - e_σ[m]) + E[X ⊆ free_k, c_k ≤ n]` (`BetaB0LineVal`).  Admission gives
`|X| + d + [ε] ≥ 8 + m`; then the bonus is zero for `m = 2`, at most the exact fibre `rows \ X` for
`m = 1`, and covered by a maximal free range for `m = 0` (`BetaB0LineRange`).

Peer facts, as explicit hypotheses: `BetaB0IdPure` (pure rows `R_1 … R_4`, `d ≥ 4`) and `BetaB0IdDP`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

noncomputable section

theorem betaB0DomLine_of (hPure : BetaB0IdPure) (hDP : BetaB0IdDP) : BetaB0DomLine := by
  intro ε X J j d π σ I e hF hadm
  obtain ⟨hjJ, hmin, hcoord⟩ := hadm
  obtain ⟨hm3, hjσ, hJc⟩ := betaLine_pivot σ hF.plus J j hjJ hmin
  have hJpos : 0 < J.card := Finset.card_pos.mpr ⟨j, hjJ⟩
  have hval := betaLine_val d π σ I e hF ε X J j
  have hej : e j.castSucc = betaEσ σ e (σ.idxOf j) := by
    unfold betaEσ; rw [hjσ]
  have hL : betaIdxValR d π σ (.line ε X J j) I e = betaLineL d π σ I e ε X (σ.idxOf j) := by
    rw [hval, hej]; rfl
  have hx : 8 + σ.idxOf j ≤ X.card + d + (if ε then 1 else 0) := by
    simp only [betaSig, betaCombPositiveCoordinate] at hcoord
    cases ε <;> simp at hcoord ⊢ <;> omega
  rw [hL]
  obtain ⟨hd2, hd8⟩ := hF.dim
  obtain ⟨hu, hv, hS, -⟩ := betaB0_Es_facts hF
  generalize hm : σ.idxOf j = m at hm3 hx
  interval_cases m
  · cases ε
    · exact betaLine_m0_false hPure hF X (by simpa using hx)
    · by_cases hd7 : d ≤ 7
      · exact betaLine_m0_true hPure hF X (by simp at hx; omega) hd7
      · have h1 := betaLine_m1_true hPure hDP hF X (by simp at hx; omega)
        refine le_trans ?_ h1
        unfold betaLineL
        linarith
  · cases ε
    · exact betaLine_m1_false hPure hF X (by simpa using hx)
    · exact betaLine_m1_true hPure hDP hF X (by simp at hx; omega)
  · exact betaLine_m2 hPure hF ε X (by omega)

end

end CatalanCore.Uniform.Content.Generic.UR
