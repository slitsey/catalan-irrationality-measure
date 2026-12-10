module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFiniteModel
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanMeasure.Parametric CatalanCore.Uniform.Content.Generic.HOL

theorem betaParametersAt_orders (S : BetaScheme) (N : ℕ) (hS : S.Covers)
    (hN : betaIntegralDilation S N) :
    let P := betaParametersAt S N
    (P.b 1 : ℚ) = S.b*N ∧ (P.A 1 : ℚ) = S.A*N ∧ (P.L 1 : ℚ) = S.L*N ∧
      (P.H 1 : ℚ) = S.Hdeg*N ∧ (P.q 1 : ℚ) = S.q*N ∧ (P.h 1 : ℚ) = S.h*N := by
  obtain ⟨hn,hb,hq,hg,hh⟩ := betaParametersAt_exact S N hS hN
  refine ⟨by simpa [Parameters.b] using hb,?_,?_,betaParametersAt_H S N hS hN,
    by simpa [Parameters.q] using hq,by simpa [Parameters.h] using hh⟩
  · simp only [Parameters.A, Parameters.b, Parameters.q, Parameters.g, Nat.mul_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hb,hq,hg,BetaScheme.A]
    ring
  · simp only [Parameters.L, Parameters.n, Parameters.b, Parameters.q, Nat.mul_one,
      Nat.cast_add, hn,hb,hq,BetaScheme.L]
    ring

private theorem betaOddHalfNumerator {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    (((p-1)/2 : ℕ) : ℚ) + 1/2 = (p : ℚ)/2 := by
  have hm := hp.out.mod_two_eq_one_iff_ne_two.mpr hp₂
  have h : 2*((p-1)/2)+1=p := by omega
  have h' : (2 : ℚ)*(((p-1)/2 : ℕ) : ℚ)+1=p := by exact_mod_cast h
  linarith

private theorem betaFloor_half_shift (h p : ℕ) :
    ⌊((h : ℚ)+1/2)/p⌋ = (h / p : ℕ) := by
  rw [Int.floor_div_natCast, Int.floor_natCast_add]
  norm_num [Int.floor_eq_iff]

theorem betaFiniteHalf_floor (h : ℕ) {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    ⌊(h : ℚ)/p + 1/2⌋ = ((h+(p-1)/2)/p : ℕ) := by
  have h₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have m := betaOddHalfNumerator hp₂
  have e : (h : ℚ)/p+1/2 = ((((h+(p-1)/2 : ℕ) : ℚ))+1/2)/p := by
    push_cast
    field_simp [h₀]
    linarith
  rw [e,betaFloor_half_shift]

theorem betaFiniteHalf_fract (h : ℕ) {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    Int.fract ((h : ℚ)/p + 1/2) = ((((h+(p-1)/2)%p : ℕ) : ℚ)+1/2)/p := by
  have h₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have m := betaOddHalfNumerator hp₂
  rw [Int.fract, betaFiniteHalf_floor h hp₂]
  have hm := Nat.mod_add_div (h+(p-1)/2) p
  have hm' : (((h+(p-1)/2)%p : ℕ) : ℚ)+(p : ℚ)*(((h+(p-1)/2)/p : ℕ) : ℚ) =
      (h : ℚ)+(((p-1)/2 : ℕ) : ℚ) := by exact_mod_cast hm
  simp only [Int.cast_natCast]
  field_simp [h₀]
  linarith only [hm',m]

/-- Exact normalization of the four finite degree bounds. The plus
half-node and the minus-node differ from the limiting bounds by
one half of a residue slot. -/
theorem betaFiniteBounds_exact (S : BetaScheme) (N : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hp₂ : p ≠ 2) (hS : S.Covers) (hN : betaIntegralDilation S N) (j : Fin 4) :
    (betaFiniteBounds (betaParametersAt S N) p j : ℚ) / (p : ℚ) =
      betaCovectorBounds S ((N : ℚ)/p) j + (if j = 1 ∨ j = 3 then 1/(2*(p : ℚ)) else 0) := by
  let P := betaParametersAt S N
  obtain ⟨_,_,_,_,hq,hh⟩ := betaParametersAt_orders S N hS hN
  have h₀ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq' : S.q*((N : ℚ)/p) = (P.q 1 : ℚ)/p := by
    change (P.q 1 : ℚ)=S.q*N at hq
    rw [hq]
    ring
  have hh' : S.h*((N : ℚ)/p) = (P.h 1 : ℚ)/p := by
    change (P.h 1 : ℚ)=S.h*N at hh
    rw [hh]
    ring
  have hq₀ := Nat.mod_lt (P.q 1) hp.out.pos
  have hh₀ := Nat.mod_lt (P.h 1) hp.out.pos
  have hφ₀ := Nat.mod_lt (P.h 1+(p-1)/2) hp.out.pos
  have hm : (p-1)/2 ≤ p := by omega
  change (betaFiniteBounds P p j : ℚ) / (p : ℚ) = _
  fin_cases j <;> simp only [betaFiniteBounds, betaCovectorBounds, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, hq', hh',
    Nat.cast_sub hφ₀.le, Nat.cast_sub hh₀.le, Nat.cast_sub hm] <;>
    simp only [Int.fract_div_natCast_eq_div_natCast_mod, betaFiniteHalf_fract _ hp₂] <;>
    norm_num <;> try ring
  all_goals simp only [Nat.cast_sub hφ₀.le, Nat.cast_sub hh₀.le, Nat.cast_sub hm]
  all_goals field_simp [h₀]
  all_goals linarith [betaOddHalfNumerator hp₂]

theorem betaFiniteCuts_exact (S : BetaScheme) (N : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hS : S.Covers) (hN : betaIntegralDilation S N)
    (hA : ((betaParametersAt S N).A 1)%p+1 < p) (j : Fin 4) :
    (betaFiniteCuts (betaParametersAt S N) p j : ℚ) / (p : ℚ) =
      betaCut S ((N : ℚ)/p) j + (if j = 1 then 1/(p : ℚ) else 0) := by
  let P := betaParametersAt S N
  obtain ⟨hb,ha,hL,hH,_,_⟩ := betaParametersAt_orders S N hS hN
  change (P.b 1 : ℚ) = S.b * N at hb
  change (P.A 1 : ℚ) = S.A * N at ha
  change (P.L 1 : ℚ) = S.L * N at hL
  change (P.H 1 : ℚ) = S.Hdeg * N at hH
  have eb : S.b*((N : ℚ)/p) = (P.b 1 : ℚ)/p := by rw [hb]; ring
  have ea : S.A*((N : ℚ)/p) = (P.A 1 : ℚ)/p := by rw [ha]; ring
  have eL : S.L*((N : ℚ)/p) = (P.L 1 : ℚ)/p := by rw [hL]; ring
  have eH : S.Hdeg*((N : ℚ)/p) = (P.H 1 : ℚ)/p := by rw [hH]; ring
  have hm : (P.A 1+1)%p = P.A 1%p+1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hp.out.one_lt, Nat.mod_eq_of_lt hA]
  change (betaFiniteCuts P p j : ℚ) / (p : ℚ) = _
  fin_cases j <;> simp [betaFiniteCuts,betaCut,betaThreshold,eb,ea,eL,eH,hm,
    Int.fract_div_natCast_eq_div_natCast_mod,add_div]

theorem betaFiniteChiZero_exact (S : BetaScheme) (N : ℕ) {p : ℕ} [hp : Fact p.Prime]
    (hp₂ : p ≠ 2) (hS : S.Covers) (hN : betaIntegralDilation S N)
    (hA : ((betaParametersAt S N).A 1)%p+1 < p) :
    betaFiniteChiZero (betaParametersAt S N) p = betaChiZero S ((N : ℚ)/p) := by
  let P := betaParametersAt S N
  obtain ⟨hb,ha,hL,hH,hq,hh⟩ := betaParametersAt_orders S N hS hN
  change (P.b 1 : ℚ) = S.b * N at hb
  change (P.A 1 : ℚ) = S.A * N at ha
  change (P.L 1 : ℚ) = S.L * N at hL
  change (P.H 1 : ℚ) = S.Hdeg * N at hH
  change (P.q 1 : ℚ) = S.q * N at hq
  change (P.h 1 : ℚ) = S.h * N at hh
  have eb : S.b*((N : ℚ)/p) = (P.b 1 : ℚ)/p := by rw [hb]; ring
  have ea : S.A*((N : ℚ)/p) = (P.A 1 : ℚ)/p := by rw [ha]; ring
  have eL : S.L*((N : ℚ)/p) = (P.L 1 : ℚ)/p := by rw [hL]; ring
  have eH : S.Hdeg*((N : ℚ)/p) = (P.H 1 : ℚ)/p := by rw [hH]; ring
  have eq : S.q*((N : ℚ)/p) = (P.q 1 : ℚ)/p := by rw [hq]; ring
  have eh : S.h*((N : ℚ)/p) = (P.h 1 : ℚ)/p := by rw [hh]; ring
  have ha₂ : (P.A 1+1)/p = P.A 1/p := by
    have e : P.A 1+1 = (P.A 1%p+1)+p*(P.A 1/p) := by have := Nat.mod_add_div (P.A 1) p; omega
    rw [e, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hA, zero_add]
  change betaFiniteChiZero P p = _
  simp only [betaFiniteChiZero,betaChiZero,eb,ea,eL,eH,eq,eh,ha₂,
    Rat.floor_natCast_div_natCast,Int.ofNat_ediv_ofNat,betaFiniteHalf_floor _ hp₂]
  ring

end CatalanCore.Uniform.Content.Generic.UR
