module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaOddPole
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFiniteApprox

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset CatalanMeasure.Parametric CatalanCore.Uniform.Content.Generic.HOL

private theorem betaCastNatSub (a b : ℕ) : ((a-b : ℕ) : ℚ) = max 0 ((a : ℚ)-b) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · have h' : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h'))]

private theorem betaTwoTruncate (a b : ℚ) (hb : 0 ≤ b) : max 0 (max 0 a-b) = max 0 (a-b) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right ha]
  · rw [max_eq_left (le_of_not_ge ha),
      max_eq_left (by linarith : 0-b ≤ 0),
      max_eq_left (by linarith : a-b ≤ 0)]

private theorem betaLowerPole_cast (P : Parameters) (p : ℕ) :
    (lowerPrimeLoss P 1 p : ℚ) =
      2*(P.n 1 : ℚ)-max 0 (min (min (p : ℚ) ((P.L 1 : ℚ)-p)) (P.A 1) -
        max (P.b 1 : ℚ) ((P.H 1 : ℚ)-2*p) - P.q 1) := by
  have hb := lowerPairCount_le_pool P 1 p
  have h : lowerPairCount P 1 p - P.q 1 ≤ 2*P.n 1 := by
    unfold Parameters.L at hb
    omega
  have he : (lowerPairCount P 1 p : ℚ) =
      max 0 (min (min (p : ℚ) (max 0 ((P.L 1 : ℚ)-p))) (P.A 1) -
        max (P.b 1 : ℚ) (max 0 ((P.H 1 : ℚ)-2*p))) := by
    unfold lowerPairCount
    simp only [betaCastNatSub,Nat.cast_min,Nat.cast_max,Nat.cast_mul,Nat.cast_ofNat]
  rw [lowerPrimeLoss,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat,betaCastNatSub,he,
    betaTwoTruncate _ _ (Nat.cast_nonneg _)]
  have hb' : (0 : ℚ) ≤ P.b 1 := Nat.cast_nonneg _
  have hmax' : (0 : ℚ) ≤ max (P.b 1 : ℚ) (P.H 1-2*p) := hb'.trans (le_max_left _ _)
  rw [max_left_comm (P.b 1 : ℚ) 0, max_eq_right hmax']
  by_cases hL : 0 ≤ (P.L 1 : ℚ)-p
  · rw [max_eq_right hL]
  · have hmin : min (min (p : ℚ) (P.L 1-p)) (P.A 1) ≤ 0 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (le_of_not_ge hL))
    have hmax : 0 ≤ max (P.b 1 : ℚ) (P.H 1-2*p) := hb'.trans (le_max_left _ _)
    have hq : (0 : ℚ) ≤ P.q 1 := Nat.cast_nonneg _
    rw [max_eq_left (le_of_not_ge hL), min_eq_right (Nat.cast_nonneg _),
      min_eq_left (Nat.cast_nonneg _), max_eq_left (by linarith : 0-max (P.b 1 : ℚ) (P.H 1-2*p)-P.q 1 ≤ 0),
      max_eq_left (by linarith : min (min (p : ℚ) (P.L 1-p)) (P.A 1) -
        max (P.b 1 : ℚ) (P.H 1-2*p)-P.q 1 ≤ 0)]

private theorem betaUpperPole_cast (P : Parameters) (p : ℕ) (hpH : p ≤ P.H 1) :
    (upperPrimeLoss P 1 p : ℚ) =
      let low := max 0 (min (P.A 1 : ℚ) ((P.L 1 : ℚ)-p) - P.b 1)
      let high := max 0 (min (p : ℚ) (P.L 1) - max (P.b 1 : ℚ) ((P.H 1 : ℚ)-p))
      let remaining := (P.L 1 : ℚ)-P.b 1-low-high
      let excess := max 0 (min (P.b 1 : ℚ) ((P.H 1 : ℚ)-p) - max 0 ((P.L 1 : ℚ)-p))
      min (2*(P.n 1 : ℚ)) (min ((P.n 1 : ℚ)+remaining) (2*remaining+low+excess)) := by
  let l := paramUpperPairHighSet P p 1
  let h := paramUpperCentralSet P p 1
  have hsub : l ∪ h ⊆ Finset.Ico (P.b 1) (P.L 1) := by
    intro j hj
    rcases Finset.mem_union.mp hj with hl | hh
    · exact paramUpperPairHighSet_subset_raw P p 1 hl
    · exact paramUpperCentralSet_subset_raw P p 1 hh
  have hcard : l.card+h.card ≤ P.L 1-P.b 1 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (paramUpperPairHighSet_disjoint_central P p 1),
      Nat.card_Ico] at hle
    exact hle
  have hL : P.b 1 ≤ P.L 1 := by unfold Parameters.L; omega
  have lcast : (l.card : ℚ) = max 0 (min (P.A 1 : ℚ) ((P.L 1 : ℚ)-p) - P.b 1) := by
    unfold l
    rw [paramUpperPairHighSet_card]
    simp only [betaCastNatSub,Nat.cast_min]
    by_cases hh : 0 ≤ (P.L 1 : ℚ)-p
    · rw [max_eq_right hh]
    · have h₁ : (0 : ℚ) ≤ P.A 1 := Nat.cast_nonneg _
      have h₂ : (0 : ℚ) ≤ P.b 1 := Nat.cast_nonneg _
      rw [max_eq_left (le_of_not_ge hh),min_eq_right h₁,max_eq_left (by linarith : 0-(P.b 1 : ℚ) ≤ 0),
        min_eq_right (by linarith : (P.L 1 : ℚ)-p ≤ P.A 1),
        max_eq_left (by linarith : (P.L 1 : ℚ)-p-P.b 1 ≤ 0)]
  have hcast : (h.card : ℚ) = max 0 (min (p : ℚ) (P.L 1) - max (P.b 1 : ℚ) ((P.H 1 : ℚ)-p)) := by
    unfold h
    rw [paramUpperCentralSet_card,betaCastNatSub,Nat.cast_min,Nat.cast_max,Nat.cast_sub hpH]
  have hret : paramUpperRetainedSize P p 1 = P.L 1-P.b 1-l.card-h.card := by
    simp only [paramUpperRetainedSize,Fintype.card_coe,paramUpperRetainedSet_card]
    dsimp only [l,h]
    rw [paramUpperPairHighSet_card,paramUpperCentralSet_card]
  have eret : (paramUpperRetainedSize P p 1 : ℚ) = (P.L 1 : ℚ)-P.b 1-(l.card : ℚ)-h.card := by
    rw [hret,Nat.cast_sub (by omega : h.card ≤ P.L 1-P.b 1-l.card),
      Nat.cast_sub (by omega : l.card ≤ P.L 1-P.b 1),Nat.cast_sub hL]
  have eexc :
      (paramUpperExceptionalSize P p 1 : ℚ) =
        max 0 (min (P.b 1 : ℚ) ((P.H 1 : ℚ)-p) - max 0 ((P.L 1 : ℚ)-p)) := by
    simp only [paramUpperExceptionalSize,Fintype.card_coe,paramUpperExceptionalSet_card,
      betaCastNatSub,Nat.cast_min,Nat.cast_sub hpH]
  have epair : paramUpperPairedSize P p 1 = l.card := by simp [paramUpperPairedSize,l]
  dsimp only
  simp only [upperPrimeLoss,Nat.cast_min,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
    eret,eexc,epair,lcast,hcast]

/-- At a legitimate integral dilation the rational density is the
finite pole count divided by the physical scale. -/
theorem betaFinitePoleLoss_scale (S : BetaScheme) (N : ℕ) {p : ℕ} (hS : S.Covers)
    (hN : betaIntegralDilation S N) (hNpos : 0 < N)
    (hpH : p ≤ (betaParametersAt S N).H 1) :
    (betaFinitePoleLoss (betaParametersAt S N) p : ℚ) =
      (N : ℚ)*betaPoleDensity S ((p : ℚ)/N) := by
  let P := betaParametersAt S N
  obtain ⟨hb,ha,hL,hH,hq,_⟩ := betaParametersAt_orders S N hS hN
  obtain ⟨hn,_,_,_,_⟩ := betaParametersAt_exact S N hS hN
  have hn' : (P.n 1 : ℚ)=S.n*N := by simpa [P,Parameters.n] using hn
  have hpos : (0 : ℚ) < N := by exact_mod_cast hNpos
  have e : (N : ℚ)*((p : ℚ)/N)=p := by field_simp
  have hge : (p : ℚ)/N ≤ S.Hdeg := by
    apply (div_le_iff₀ hpos).mpr
    rw [← hH]
    exact_mod_cast hpH
  have hscale : 2*((p : ℚ)/N) ≤ S.Hdeg ↔ 2*p ≤ P.H 1 := by
    rw [← mul_div_assoc,(div_le_iff₀ hpos),← hH]
    exact_mod_cast (Iff.rfl : 2*p ≤ P.H 1 ↔ 2*p ≤ P.H 1)
  unfold betaFinitePoleLoss betaPoleDensity
  rw [if_neg (not_lt_of_ge hge)]
  by_cases h : 2*p ≤ P.H 1
  · rw [if_pos h, if_pos (hscale.mpr h),betaLowerPole_cast]
    simp only [mul_sub,mul_min_of_nonneg _ _ hpos.le,mul_max_of_nonneg _ _ hpos.le,mul_zero,
      mul_left_comm (N : ℚ) 2,e, mul_comm (N : ℚ) S.n,mul_comm (N : ℚ) S.b,
      mul_comm (N : ℚ) S.A,mul_comm (N : ℚ) S.L,mul_comm (N : ℚ) S.Hdeg,
      mul_comm (N : ℚ) S.q,← hn',← hb,← ha,← hL,← hH,← hq] <;> rfl
  · rw [if_neg h, if_neg (fun hh => h (hscale.mp hh)),betaUpperPole_cast P p hpH]
    simp only [mul_add,mul_sub,mul_min_of_nonneg _ _ hpos.le,mul_max_of_nonneg _ _ hpos.le,mul_zero,
      mul_left_comm (N : ℚ) 2,e, mul_comm (N : ℚ) S.n,mul_comm (N : ℚ) S.b,
      mul_comm (N : ℚ) S.A,mul_comm (N : ℚ) S.L,mul_comm (N : ℚ) S.Hdeg,
      ← hn',← hb,← ha,← hL,← hH] <;> rfl

end CatalanCore.Uniform.Content.Generic.UR
