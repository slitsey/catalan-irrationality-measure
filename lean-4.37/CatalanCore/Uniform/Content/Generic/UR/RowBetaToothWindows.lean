module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFiniteWindows

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric

def betaFiniteActiveAt (P : Parameters) (p s : ℕ) : Finset BetaModelRow :=
  (if s < (P.A 1+1)%p then {.a} else ∅) ∪
    (if s < P.L 1%p then {.l₁,.l₂} else ∅) ∪
    (if P.b 1%p ≤ s then {.b} else ∅) ∪
    (if P.H 1%p ≤ s then {.h₁,.h₂} else ∅)

theorem betaFiniteExpectedDim_active (P : Parameters) {p s : ℕ} (hs : s < p) :
    betaFiniteExpectedDim P p s = betaFiniteChiZero P p + 3 - (betaFiniteActiveAt P p s).card := by
  rw [betaFiniteExpectedDim_drops P hs]
  unfold betaFiniteActiveAt
  split_ifs <;> simp [Finset.card_insert_of_notMem] <;> omega

theorem betaToothEndpoint_nonneg (T p s : ℕ) (hs : s < p) :
    0 ≤ betaToothEndpoint T p s := by
  rw [betaToothEndpoint, betaCeil_tooth T p s hs]
  have h : 0 ≤ ((T/p : ℕ) : ℤ) := Int.natCast_nonneg _
  split_ifs <;> omega

/-- The actual integers on a tooth start at the ceiling of the
lower endpoint. This includes a cut at residue zero. -/
theorem betaToothEndpoint_le_iff (T p s u : ℕ) (hp : 0 < p) :
    betaToothEndpoint T p s ≤ (u : ℤ) ↔ T ≤ u*p+s := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  rw [betaToothEndpoint, Int.ceil_le]
  push_cast
  rw [div_le_iff₀ hp', sub_le_iff_le_add]
  exact_mod_cast (Iff.rfl : T ≤ u*p+s ↔ T ≤ u*p+s)

theorem betaToothWindow_card (a b p s : ℕ) (hs : s < p) (ha : a ≤ b) :
    let lo := (betaToothEndpoint a p s).toNat
    let hi := (betaToothEndpoint b p s).toNat
    ((Finset.Ico lo hi).card : ℤ) = betaToothEndpoint b p s - betaToothEndpoint a p s := by
  have hp : 0 < p := by omega
  have ha0 := betaToothEndpoint_nonneg a p s hs
  have hb0 := betaToothEndpoint_nonneg b p s hs
  have hab : betaToothEndpoint a p s ≤ betaToothEndpoint b p s := by
    have hb := Int.toNat_of_nonneg hb0
    have hNat : b ≤ (betaToothEndpoint b p s).toNat*p+s :=
      (betaToothEndpoint_le_iff b p s _ hp).mp (by rw [hb])
    have h := (betaToothEndpoint_le_iff a p s _ hp).mpr (ha.trans hNat)
    rwa [hb] at h
  dsimp only
  rw [Nat.card_Ico]
  omega

theorem betaToothWindow_mem (a b p s u : ℕ) (hs : s < p) :
    u ∈ Finset.Ico (betaToothEndpoint a p s).toNat (betaToothEndpoint b p s).toNat ↔
      a ≤ u*p+s ∧ u*p+s < b := by
  have hp : 0 < p := by omega
  have ha := betaToothEndpoint_nonneg a p s hs
  have hb := betaToothEndpoint_nonneg b p s hs
  have h₁ := betaToothEndpoint_le_iff a p s u hp
  have h₂ := betaToothEndpoint_le_iff b p s u hp
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨h₁.mp (by omega),lt_of_not_ge (fun hn => by have := h₂.mpr hn; omega)⟩
  · rintro ⟨hl,hr⟩
    refine ⟨by have := h₁.mpr hl; omega,?_⟩
    by_contra! h
    exact (not_le_of_gt hr) (h₂.mp (by omega))

end CatalanCore.Uniform.Content.Generic.UR
