module

public import CatalanCore.Uniform.Content.Generic.UR.BetaLawG
public import CatalanCore.Uniform.Content.Generic.UR.BetaSpecialPrimes
public import CatalanCore.Uniform.Content.Machine.C04Contract

/-! # Beta-Cauchy Theorem B package: the template-independent fields

Each field of `ConstructionType GExpr.tailEmit betaLawG` that does not mention the template is a
standalone theorem with the field's exact type.  The window and the bulk constant are made total
(`window_pos`, `bulkL_pos` are unguarded in `ConstructionType`) and agree with `S.Hdeg` and
`2 S.Hdeg + 25` on the guard.  No frozen module is imported.
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric GaussField Filter
open scoped Topology

noncomputable section

/-- conductor. -/
def betaConductor (_S : BetaScheme) : ℕ := 1

theorem betaConductor_pos (S : BetaScheme) : 0 < betaConductor S := Nat.one_pos

/-- window: `S.Hdeg` on the guard (`1` elsewhere, so that `window_pos` is unguarded). -/
def betaWindow (S : BetaScheme) : ℚ := if betaGuard S then S.Hdeg else 1

theorem betaGuard_Hdeg_pos {S : BetaScheme} (hS : betaGuard S) : 0 < S.Hdeg := by
  obtain ⟨⟨hn, hb, hq, hg, hh, -⟩, -, hlt⟩ := hS
  unfold BetaScheme.Hdeg BetaScheme.C BetaScheme.L
  linarith

theorem betaWindow_eq {S : BetaScheme} (hS : betaGuard S) : betaWindow S = S.Hdeg := by
  unfold betaWindow; rw [if_pos hS]

theorem betaWindow_pos (S : BetaScheme) : 0 < betaWindow S := by
  unfold betaWindow
  split_ifs with h
  · exact betaGuard_Hdeg_pos h
  · exact one_pos

/-- conductor_special: vacuous, no prime divides `1`. -/
theorem betaConductor_special (S : BetaScheme) :
    ∀ p, p.Prime → p ∣ betaConductor S → p ∈ betaSpecial S := by
  intro p hp hd
  exact absurd (Nat.dvd_one.mp hd) hp.ne_one

/-- specialRate_tendsto, on `betaLawG`'s guard. -/
theorem betaSpecialRate_tendsto_G (S : BetaScheme) (hS : betaGuard S) :
    ∀ p ∈ betaSpecial S,
      Tendsto (fun n : ℕ => betaSpecialScore S n p / (n : ℝ) ^ 2) atTop
        (𝓝 ((betaSpecialRate S p : ℚ) : ℝ)) :=
  fun p hp => betaSpecialRate_tendsto S hS.1 hS.2.2 p hp

/-- special_below, on `betaLawG`. -/
theorem betaSpecial_below_G (S : BetaScheme) (hS : betaGuard S) :
    ∀ (k p : ℕ), p ∈ betaSpecial S →
      (p : ℝ) ≤ (betaLawG.scale S k : ℝ) * ((betaWindow S : ℚ) : ℝ) →
      (betaSpecialScore S (betaLawG.scale S k) p : EReal) ≤
        valE (intValQ (betaLawG.valuation S (betaLawG.scale S k) p)) :=
  fun k p hp _ => betaSpecial_below S hS.1 hS.2.1 hS.2.2 k p hp

/-- bad: empty. -/
def betaBad (_S : BetaScheme) (_n : ℕ) : Finset ℕ := ∅

theorem betaBad_mass (S : BetaScheme) (_hS : betaGuard S) :
    ∃ K : ℝ, ∀ n, ∑ p ∈ betaBad S n, Real.log (p : ℝ) ≤ K * Real.log ((n : ℝ) + 1) :=
  ⟨0, fun n => by simp [betaBad]⟩

/-- bulkL (`2 Hdeg + 25` on the guard). -/
def betaBulkL (S : BetaScheme) : ℝ := 2 * max (S.Hdeg : ℝ) 0 + 25

theorem betaBulkL_pos (S : BetaScheme) : 0 < betaBulkL S := by
  unfold betaBulkL
  have := le_max_right (S.Hdeg : ℝ) 0
  linarith

theorem betaH1_cast (S : BetaScheme) (n : ℕ) (hS : S.Covers) (hn : S.ScaleOK n) :
    (((betaParametersAt S n).H 1 : ℕ) : ℝ) = (S.Hdeg : ℝ) * n := by
  have h := betaParametersAt_H S n hS ((betaScaleOK_iff S n).mp hn)
  exact_mod_cast h

theorem betaN1_cast (S : BetaScheme) (n : ℕ) (hS : S.Covers) (hn : S.ScaleOK n) :
    (((betaParametersAt S n).n 1 : ℕ) : ℝ) = (S.n : ℝ) * n := by
  have h := (betaParametersAt_exact S n hS ((betaScaleOK_iff S n).mp hn)).1
  have h' : (((betaParametersAt S n).n 1 : ℕ) : ℚ) = S.n * n := by simpa [Parameters.n] using h
  exact_mod_cast h'

/-- bulk_cover. -/
theorem betaBulk_cover (S : BetaScheme) (hS : betaGuard S) :
    ∀ (k p : ℕ), p.Prime → p ∉ betaSpecial S → p ∉ betaBad S (betaLawG.scale S k) →
      betaBulkL S * (betaLawG.scale S k : ℝ) < (p : ℝ) ^ 2 →
      (p : ℝ) ≤ (betaLawG.scale S k : ℝ) * ((betaWindow S : ℚ) : ℝ) →
      betaLawG.bulk S (betaLawG.scale S k) p := by
  intro k p hp hsp _ hlt _
  obtain ⟨hcov, hM, hg⟩ := hS
  have hH : 0 < S.Hdeg := betaGuard_Hdeg_pos ⟨hcov, hM, hg⟩
  have hp2 : p ≠ 2 := fun h => hsp (by simp [betaSpecial, h])
  have hok := betaLawG_scale_ok S k
  set n := betaLawG.scale S k with hn
  have hn1 : 1 ≤ n := betaLawG_scale_pos S k
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hmax : max (S.Hdeg : ℝ) 0 = S.Hdeg := max_eq_left (by exact_mod_cast hH.le)
  have hHr : (0 : ℝ) < S.Hdeg := by exact_mod_cast hH
  unfold betaBulkL at hlt
  rw [hmax] at hlt
  have hp25 : 25 < p ^ 2 := by
    have : (25 : ℝ) < (p : ℝ) ^ 2 := by nlinarith [mul_nonneg hHr.le (by linarith : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have hp6 : 6 ≤ p := by nlinarith
  have hH1 := betaH1_cast S n hcov hok
  refine ⟨hp, hcov, hM, hok, hp2, by omega, ?_, hg⟩
  have hle : (betaParametersAt S n).H 1 + p ≤ p ^ 2 := by
    have hpr : (6 : ℝ) ≤ p := by exact_mod_cast hp6
    have : (((betaParametersAt S n).H 1 : ℕ) : ℝ) + p ≤ (p : ℝ) ^ 2 := by
      rw [hH1]; nlinarith [mul_pos hHr (by linarith : (0 : ℝ) < n)]
    exact_mod_cast this
  omega


/-- The one-by-one pencil (`n = 1`, all other orders `0`): the entries are `0` and `4`. -/
theorem betaUnitEntry_base : filteredEntryRat ⟨1, 0, 0, 0, 0⟩ 0 1 0 0 = 0 := by
  simp [filteredEntryRat, filterCoeffRat, rawEntryRat, Parameters.q, Parameters.b, Parameters.H,
    Parameters.C, Parameters.L, Parameters.n, Parameters.g, Parameters.h, rowP, rowD, rowDistance,
    rowOffset, OAI.InternalCatalan.momentRat, OAI.InternalCatalan.boundaryMinus,
    OAI.InternalCatalan.reversedRow]

theorem betaUnitEntry_cat : filteredCatalanCoeffRat ⟨1, 0, 0, 0, 0⟩ 1 0 0 = 4 := by
  simp [filteredCatalanCoeffRat, filterCoeffRat, rawCatalanCoeffRat, Parameters.q, Parameters.b,
    Parameters.H, Parameters.C, Parameters.L, Parameters.n, Parameters.g, Parameters.h, rowP,
    rowDistance, rowOffset, OAI.InternalCatalan.reversedRow]

theorem betaUnit_pencil_nonneg (P : Parameters) (h : P = ⟨1, 0, 0, 0, 0⟩) :
    0 ≤ gaussVal 2 Unit (betaGaussX 2 • (measureCatalanMatrix P 1).map (betaGaussRat 2) +
      (measureBaseMatrix P 1).map (betaGaussRat 2)).det := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  subst h
  letI : Unique (Fin ((⟨1, 0, 0, 0, 0⟩ : Parameters).n 1)) := inferInstanceAs (Unique (Fin 1))
  rw [Matrix.det_unique]
  have hd : ((default : Fin ((⟨1, 0, 0, 0, 0⟩ : Parameters).n 1)) : ℕ) = 0 := rfl
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, measureCatalanMatrix,
    measureBaseMatrix, Matrix.of_apply, hd, betaUnitEntry_base,
    betaUnitEntry_cat, smul_eq_mul, map_zero, add_zero]
  rw [AddValuation.map_mul]
  have h4 : gaussVal 2 Unit (betaGaussRat 2 4) = ((2 : ℤ) : WithTop ℤ) := by
    rw [betaGaussRat_valuation 2 4 (by norm_num)]
    have : padicValRat 2 (4 : ℚ) = 2 := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow (p := 2) (q := (2 : ℚ)) (k := 2)]
      have h2 : padicValRat 2 (2 : ℚ) = 1 := by
        simpa using padicValRat.self (p := 2) (by norm_num)
      rw [h2]; norm_num
    rw [this]
  rw [h4]
  exact add_nonneg (betaGaussX_nonneg 2) (by exact_mod_cast (by norm_num : (0 : ℤ) ≤ 2))

/-- exterior. -/
theorem betaExterior (S : BetaScheme) (hS : betaGuard S) :
    ∀ (k p : ℕ), p.Prime →
      (betaLawG.scale S k : ℝ) * ((betaWindow S : ℚ) : ℝ) < p →
      (0 : WithTop ℤ) ≤ betaLawG.valuation S (betaLawG.scale S k) p := by
  intro k p hp hlt
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hcov, hM, hg⟩ := hS
  have hok := betaLawG_scale_ok S k
  change (0 : WithTop ℤ) ≤ betaLawValuation S (betaLawG.scale S k) p
  rw [betaLawValuation_eq_gauss S _ p hcov hM hok]
  rw [betaWindow_eq ⟨hcov, hM, hg⟩] at hlt
  set n := betaLawG.scale S k with hn
  have hH1 := betaH1_cast S n hcov hok
  have hH1p : (betaParametersAt S n).H 1 < p := by
    have : (((betaParametersAt S n).H 1 : ℕ) : ℝ) < p := by rw [hH1]; linarith
    exact_mod_cast this
  by_cases hp2 : p = 2
  · subst hp2
    have hn1 := betaN1_cast S n hcov hok
    have hpos : 0 < (betaParametersAt S n).n 1 := by
      have hSn : (0 : ℝ) < S.n := by
        have : (0 : ℚ) < S.n := by
          have := hcov.2.2.2.1
          linarith
        exact_mod_cast this
      have hnp : (0 : ℝ) < n := by exact_mod_cast betaLawG_scale_pos S k
      have : (0 : ℝ) < (((betaParametersAt S n).n 1 : ℕ) : ℝ) := by rw [hn1]; exact mul_pos hSn hnp
      exact_mod_cast this
    have hP : betaParametersAt S n = ⟨1, 0, 0, 0, 0⟩ := by
      generalize betaParametersAt S n = P at hpos hH1p ⊢
      obtain ⟨a, b, c, d, e⟩ := P
      simp only [Parameters.H, Parameters.C, Parameters.L, Parameters.n, Parameters.b, Parameters.q,
        Parameters.g, Parameters.h] at hpos hH1p
      have : a = 1 := by omega
      have : b = 0 := by omega
      have : c = 0 := by omega
      have : d = 0 := by omega
      have : e = 0 := by omega
      subst_vars; rfl
    exact betaUnit_pencil_nonneg _ hP
  · have h := betaLawGaussOdd_log_valuation S n hp2
    have hz : Nat.log p ((betaParametersAt S n).H 1) = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hH1p)
    change ((((betaParametersAt S n).n 1 : ℤ) * (-6 * (Nat.log p ((betaParametersAt S n).H 1) : ℤ)) :
      ℤ) : WithTop ℤ) ≤ _ at h
    simpa [hz] using h

/-- exceptional: witness `-6 · n1 · ⌊log_p H1⌋`. -/
theorem betaExceptional (S : BetaScheme) (hS : betaGuard S) :
    GuardedFormulaExceptional (betaLawG.scale S) ((betaWindow S : ℚ) : ℝ) (betaSpecial S)
      (betaLawG.valuation S) := by
  obtain ⟨hcov, hM, hg⟩ := hS
  have hH : 0 < S.Hdeg := betaGuard_Hdeg_pos ⟨hcov, hM, hg⟩
  have hHr : (0 : ℝ) < S.Hdeg := by exact_mod_cast hH
  have hSn : (0 : ℝ) ≤ S.n := by exact_mod_cast hcov.1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(S.Hdeg : ℝ) + 1, 6 * (S.n : ℝ) * (1 + |Real.log (S.Hdeg : ℝ)| / Real.log 2),
    6 * (S.n : ℝ), by positivity, by positivity, ?_⟩
  intro k p hpF hpos
  dsimp only
  intro hsp _
  have hp : p.Prime := hpF.out
  have hp2 : p ≠ 2 := fun h => hsp (by simp [betaSpecial, h])
  have hok := betaLawG_scale_ok S k
  set n := betaLawG.scale S k with hn
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hH1 := betaH1_cast S n hcov hok
  have hN1 := betaN1_cast S n hcov hok
  refine ⟨(((betaParametersAt S n).n 1 : ℤ) * (-6 * (Nat.log p ((betaParametersAt S n).H 1) : ℤ))),
    ?_, ?_, ?_⟩
  · change _ ≤ betaLawValuation S n p
    rw [betaLawValuation_eq_gauss S _ p hcov hM hok]
    exact betaLawGaussOdd_log_valuation S n hp2
  · set Lg := Nat.log p ((betaParametersAt S n).H 1) with hLg
    have habs : |(((((betaParametersAt S n).n 1 : ℤ) * (-6 * (Lg : ℤ))) : ℤ) : ℝ)| =
        6 * ((S.n : ℝ) * n) * Lg := by
      push_cast
      rw [hN1]
      rw [abs_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) Lg, mul_nonneg hSn (by linarith : (0 : ℝ) ≤ n)])]
      ring
    rw [habs]
    have hn0 : (0 : ℝ) ≤ n * Real.log ((n : ℝ) + 1) := by
      have : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      positivity
    by_cases hL0 : Lg = 0
    · rw [hL0]; simp only [Nat.cast_zero, mul_zero, zero_mul]
      have hC : 0 ≤ 6 * (S.n : ℝ) * (1 + |Real.log (S.Hdeg : ℝ)| / Real.log 2) := by positivity
      exact mul_nonneg hC hn0
    · have hH1ne : (betaParametersAt S n).H 1 ≠ 0 := by
        intro h0; apply hL0; rw [hLg, h0]; simp
      have hpow : p ^ Lg ≤ (betaParametersAt S n).H 1 := Nat.pow_log_le_self p hH1ne
      have hH1pos : (0 : ℝ) < (((betaParametersAt S n).H 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hH1ne
      have h1 : (Lg : ℝ) * Real.log p ≤ Real.log (((betaParametersAt S n).H 1 : ℕ) : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _) (by exact_mod_cast hpow)
      have hnpos : (0 : ℝ) < n := by linarith
      have h2 : Real.log (((betaParametersAt S n).H 1 : ℕ) : ℝ) =
          Real.log (S.Hdeg : ℝ) + Real.log n := by
        rw [hH1, Real.log_mul hHr.ne' hnpos.ne']
      have hn2 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hnpos (by linarith)
      have hl2n : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
      have h3 : Real.log (S.Hdeg : ℝ) ≤ |Real.log (S.Hdeg : ℝ)| / Real.log 2 * Real.log ((n : ℝ) + 1) := by
        have h4 : |Real.log (S.Hdeg : ℝ)| ≤ |Real.log (S.Hdeg : ℝ)| / Real.log 2 * Real.log ((n : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
          exact mul_le_mul_of_nonneg_left hl2n (abs_nonneg _)
        exact (le_abs_self _).trans h4
      have h5 : (Lg : ℝ) * Real.log p ≤ (1 + |Real.log (S.Hdeg : ℝ)| / Real.log 2) *
          Real.log ((n : ℝ) + 1) := by linarith
      have hc : 0 ≤ 6 * ((S.n : ℝ) * n) := by positivity
      calc 6 * ((S.n : ℝ) * n) * Lg * Real.log p
          = 6 * ((S.n : ℝ) * n) * ((Lg : ℝ) * Real.log p) := by ring
        _ ≤ 6 * ((S.n : ℝ) * n) * ((1 + |Real.log (S.Hdeg : ℝ)| / Real.log 2) *
              Real.log ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left h5 hc
        _ = _ := by ring
  · intro hE
    set Lg := Nat.log p ((betaParametersAt S n).H 1) with hLg
    have hH1lt : (betaParametersAt S n).H 1 < p ^ 2 := by
      have : (((betaParametersAt S n).H 1 : ℕ) : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by
        push_cast; rw [hH1]; nlinarith
      exact_mod_cast this
    have hL1 : Lg ≤ 1 := by
      by_cases h0 : (betaParametersAt S n).H 1 = 0
      · rw [hLg, h0]; simp
      · have := Nat.log_lt_of_lt_pow h0 hH1lt
        omega
    have habs : |(((((betaParametersAt S n).n 1 : ℤ) * (-6 * (Lg : ℤ))) : ℤ) : ℝ)| =
        6 * ((S.n : ℝ) * n) * Lg := by
      push_cast
      rw [hN1]
      rw [abs_of_nonpos (by nlinarith [Nat.cast_nonneg (α := ℝ) Lg, mul_nonneg hSn (by linarith : (0 : ℝ) ≤ n)])]
      ring
    rw [habs]
    have hL1r : (Lg : ℝ) ≤ 1 := by exact_mod_cast hL1
    have hc : 0 ≤ 6 * ((S.n : ℝ) * n) := by positivity
    calc 6 * ((S.n : ℝ) * n) * Lg ≤ 6 * ((S.n : ℝ) * n) * 1 :=
          mul_le_mul_of_nonneg_left hL1r hc
      _ = 6 * (S.n : ℝ) * n := by ring

#print axioms betaWindow_pos
#print axioms betaBulk_cover
#print axioms betaExterior
#print axioms betaExceptional
#print axioms betaSpecial_below_G
#print axioms betaSpecialRate_tendsto_G
#print axioms betaBad_mass
#print axioms betaConductor_special

end

end CatalanCore.Uniform.Content.Generic.UR
