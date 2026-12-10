module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Real

/-! # Beta B0: the main theorem from the six domination statements (BB-assembly)

`betaB0_main_of_dom`: at every feasible point the law's full family maximum equals the B0 maximum,
given the domination of every kind of atom (`BetaB0DomF2`, …, proved in the domination modules).
`B0 ⊆ family` is `betaB0Idx_mem_family`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

noncomputable section

theorem betaB0_main_of_dom (hf2 : BetaB0DomF2) (hf1 : BetaB0DomF1) (hcf : BetaB0DomCombFull)
    (hcm : BetaB0DomCombMinus) (hl : BetaB0DomLine) (hp : BetaB0DomPlane)
    (d : ℕ) (π : List (Fin 4)) (σ : List (Fin 3)) (I : Fin 5 → ℝ) (e : Fin 4 → ℝ)
    (h : BetaFeas d π σ I e) : betaFullMax d π σ I e = betaB0Max d π σ I e := by
  apply le_antisymm
  · refine maxR_le _ (maxR_nonneg _ _) fun a ha => ?_
    obtain ⟨-, hadm⟩ := (mem_betaFamilyIdx _ _).mp ha
    cases a with
    | full =>
      exact le_maxR (fun b : BetaB0Idx => betaIdxValR d π σ (b.toIdx σ) I e) (a := BetaB0Idx.full) (by unfold betaB0Idx; exact List.mem_cons_self)
    | f2 X i m => exact hf2 X i m d π σ I e h hadm
    | f1 X i m r => exact hf1 X i m r d π σ I e h hadm
    | combFull ε => exact hcf ε d π σ I e h hadm
    | combMinus => exact hcm d π σ I e h hadm
    | line ε X J j => exact hl ε X J j d π σ I e h hadm
    | plane ε X J j => exact hp ε X J j d π σ I e h hadm
  · refine maxR_le _ (maxR_nonneg _ _) fun b hb => ?_
    exact le_maxR (fun a => betaIdxValR d π σ a I e) (betaB0Idx_mem_family d π σ h.dim.1 h.dim.2 h.plus b hb)

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaB0_main_of_dom
