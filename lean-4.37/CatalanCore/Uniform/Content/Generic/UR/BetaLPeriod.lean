module

public import CatalanCore.Uniform.Content.Generic.UR.BetaB0Template
public import CatalanCore.Uniform.Content.Generic.UR.BetaTemplateTail

/-! # The tail period of the padded B0 template, by structure

`TailCompiler.scorePeriod` is a plain `lcm` over the template tree, so it can be bounded without
walking the 1,008 type leaves in one kernel declaration: a divisibility theorem takes the facts about
each guard and each leaf as hypotheses (`betaB0Pad_period_dvd`), and a root checks them in groups
(one declaration per dimension `d`).  `betaB0Pad_period_eq` closes the other direction from the
slope denominators of the seven floor forms (`betaBind_den_dvd`).  Valid for every design.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open TailCompiler GuardedDensity CatalanCore.Uniform.Content.Generic.HOL

theorem betaSelect_period_dvd {α : Type} (g : α → Guard) (f : α → GExpr) (n : ℕ) :
    ∀ L : List α, (∀ x ∈ L, guardPeriod (g x) ∣ n ∧ scorePeriod (f x) ∣ n) →
      scorePeriod (betaSelect g f L) ∣ n
  | [], _ => by
    simp only [betaSelect, betaZeroE, scorePeriod]
    exact one_dvd n
  | x :: xs, h => by
    simp only [betaSelect, scorePeriod, Nat.lcm_dvd_iff]
    exact ⟨(h x List.mem_cons_self).1, (h x List.mem_cons_self).2,
      betaSelect_period_dvd g f n xs fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- The leaf conditions of the type tree, one dimension `d`. -/
def betaDimPeriodOk (S : BetaScheme) (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr) (n d : ℕ) : Bool :=
  betaCutOrders.all fun π =>
    decide (guardPeriod (betaCutGuard S π) ∣ n) &&
      betaPlusOrders.all fun σ =>
        decide (guardPeriod (betaPlusGuard S σ) ∣ n) && decide (scorePeriod (leaf d π σ) ∣ n)

theorem betaTypeTree_period_dvd (S : BetaScheme)
    (leaf : ℕ → List (Fin 4) → List (Fin 3) → GExpr) (n : ℕ)
    (hd : ∀ d ∈ betaDims, guardPeriod (betaDimGuard S d) ∣ n)
    (h : ∀ d ∈ betaDims, betaDimPeriodOk S leaf n d = true) :
    scorePeriod (betaTypeTree S leaf) ∣ n := by
  unfold betaTypeTree
  apply betaSelect_period_dvd
  intro d hdm
  refine ⟨hd d hdm, ?_⟩
  have hh := h d hdm
  unfold betaDimPeriodOk at hh
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
  apply betaSelect_period_dvd
  intro π hπ
  obtain ⟨h1, h2⟩ := hh π hπ
  refine ⟨h1, ?_⟩
  apply betaSelect_period_dvd
  intro σ hσ
  exact ⟨(h2 σ hσ).1, (h2 σ hσ).2⟩

theorem betaB0Pad_period_dvd (S : BetaScheme) (n : ℕ)
    (hpad : guardPeriod (betaPadGuard (betaPadN S)) ∣ n)
    (hfl : ∀ k : Fin 7, intPeriod (.floor (betaForm S k).toAffine) ∣ n)
    (habove : guardPeriod (betaAboveGuard S) ∣ n) (hwin : guardPeriod (betaWindowGuard S) ∣ n)
    (hpole : scorePeriod (.scale (-1) (betaPoleExpr S)) ∣ n)
    (htree : scorePeriod (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ) ∣ n)
    :
    scorePeriod (betaTemplateB0PadOf S) ∣ n := by
  have haff : scorePeriod (betaAff (-2 * S.n) 0 0) ∣ n := by
    simp only [betaAff, scorePeriod]; exact one_dvd n
  have hzero : scorePeriod betaZeroE ∣ n := by
    simp only [betaZeroE, scorePeriod]; exact one_dvd n
  have hsum : ∀ (k : Fin 7) (E : GExpr), scorePeriod E ∣ n →
      scorePeriod (.sum (.floor (betaForm S k).toAffine) (.floor (betaForm S k).toAffine) E) ∣ n := by
    intro k E hE
    simp only [scorePeriod, Nat.lcm_dvd_iff]
    exact ⟨⟨hfl k, hfl k⟩, hE⟩
  have hb : scorePeriod (GExpr.choose (betaAboveGuard S) betaZeroE
      (.choose (betaWindowGuard S) (.add (betaAff (-2 * S.n) 0 0)
        (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ)) (.scale (-1) (betaPoleExpr S)))) ∣ n := by
    simp only [scorePeriod, Nat.lcm_dvd_iff]
    exact ⟨habove, hzero, hwin, ⟨haff, htree⟩, hpole⟩
  have hE : scorePeriod (betaTemplateB0Of S) ∣ n :=
    hsum 0 _ (hsum 1 _ (hsum 2 _ (hsum 3 _ (hsum 4 _ (hsum 5 _ (hsum 6 _ hb))))))
  unfold betaTemplateB0PadOf betaPad
  simp only [scorePeriod, Nat.lcm_dvd_iff]
  exact ⟨hpad, hE, hE⟩

/-- **The period, exactly.** `n` bounds it above (`betaB0Pad_period_dvd`) and some floor form has
slope denominator `n`. -/
theorem betaB0Pad_period_eq (S : BetaScheme) (n : ℕ) (hdvd : scorePeriod (betaTemplateB0PadOf S) ∣ n)
    (κ : Fin 7) (hκ : (betaSlope S κ).den = n) : scorePeriod (betaTemplateB0PadOf S) = n := by
  refine Nat.dvd_antisymm hdvd ?_
  have h1 : (betaSlope S κ).den ∣ scorePeriod (betaBind S
      (GExpr.choose (betaAboveGuard S) betaZeroE
      (.choose (betaWindowGuard S) (.add (betaAff (-2 * S.n) 0 0)
        (betaTypeTree S fun d π σ => betaGainExprB0 S d π σ)) (.scale (-1) (betaPoleExpr S))))) :=
    betaBind_den_dvd S _ κ
  rw [hκ] at h1
  have h2 : n ∣ scorePeriod (betaTemplateB0Of S) := h1
  unfold betaTemplateB0PadOf betaPad
  simp only [scorePeriod]
  exact h2.trans ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))

#print axioms betaB0Pad_period_dvd
#print axioms betaB0Pad_period_eq

end CatalanCore.Uniform.Content.Generic.UR
