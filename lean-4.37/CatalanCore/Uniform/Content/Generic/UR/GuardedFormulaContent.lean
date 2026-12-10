module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationBadPrimes
public import CatalanCore.Uniform.Content.Machine.C04Contract

@[expose] public section

/-! Transfer a class-indexed guarded density to signed determinant content. -/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set
open scoped Topology

/-- The formula's own score in the bulk, on the admitted scales. -/
def GuardedFormulaBulkBound {M : ℕ} (scale : ℕ → ℕ) (X : ℝ)
    (Φ : ZMod M → ℝ → ℝ) (bad : ℕ → Finset ℕ) (special : Finset ℕ)
    (V : ℕ → ℕ → WithTop ℤ) : Prop :=
  ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧
    ∀ (k p : ℕ) [Fact p.Prime], 0 < scale k →
      let n := scale k
      p ∉ special → p ∉ bad n → L * (n : ℝ) < (p : ℝ) ^ 2 → (p : ℝ) ≤ (n : ℝ) * X →
      ∃ w : ℤ, (w : WithTop ℤ) ≤ V n p ∧
        |(w : ℝ) - (n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / (n : ℝ))| ≤
          C * ((n : ℝ) / (p : ℝ)) ^ 2

/- The C04 witness contract is re-exported from Machine.C04Contract. -/


private theorem guarded_prime_log_window {X : ℝ} (hX : 1 ≤ X) {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hW : (p : ℝ) ≤ (n : ℝ) * X) :
    Real.log (p : ℝ) ≤ (1 + Real.log X / Real.log 2) * Real.log ((n : ℝ) + 1) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : Real.log 2 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hr : 0 ≤ Real.log X / Real.log 2 := div_nonneg (Real.log_nonneg hX) hlog2.le
  have hmul := mul_le_mul_of_nonneg_left h₂ hr
  have hcancel : Real.log X / Real.log 2 * Real.log 2 = Real.log X := by field_simp
  rw [hcancel] at hmul
  calc
    _ ≤ Real.log (((n : ℝ) + 1) * X) := Real.log_le_log (Nat.cast_pos.mpr hp.pos)
      (hW.trans (mul_le_mul_of_nonneg_right (by linarith) hXpos.le))
    _ = Real.log ((n : ℝ) + 1) + Real.log X := Real.log_mul (by positivity) hXpos.ne'
    _ ≤ _ := by nlinarith only [hmul]

/-- A guarded formula's signed value bounds the actual normalized content on the
physical prime window. The evaluation identity uses the class average and any special rates. -/
theorem guarded_formula_content (M : ℕ) [NeZero M] (scale : ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop) {X : ℝ} (hX : 0 < X)
    (Φ : ZMod M → ℝ → ℝ) (cells : ∀ r : ZMod M, IsUnit r → CellData (Φ r))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hΦ : ∀ r x, 0 < x → x ≤ X → |Φ r x| ≤ C₀)
    (bad : ℕ → Finset ℕ) {K : ℝ}
    (hMass : ∀ n, ∑ p ∈ bad n, Real.log (p : ℝ) ≤ K * Real.log ((n : ℝ) + 1))
    (special : Finset ℕ) (hSpecialPrime : ∀ p ∈ special, p.Prime)
    (hConductor : ∀ p, p.Prime → p ∣ M → p ∈ special)
    (specialScore : ℕ → ℕ → ℝ) (specialRate : ℕ → ℝ)
    (hSpecialRate : ∀ p ∈ special,
      Tendsto (fun n : ℕ => specialScore n p / (n : ℝ) ^ 2) atTop (𝓝 (specialRate p)))
    (V : ℕ → ℕ → WithTop ℤ)
    (hSpecialBelow : ∀ k p : ℕ, p ∈ special → (p : ℝ) ≤ ((scale k : ℕ) : ℝ) * X →
      (specialScore (scale k) p : EReal) ≤ valE (intValQ (V (scale k) p)))
    (hBulk : GuardedFormulaBulkBound scale X Φ bad special V)
    (hExceptional : GuardedFormulaExceptional scale X special V)
    {value : ℝ}
    (hEval : (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, ∫ x in Ioo 0 X, Φ r x) +
      ∑ p ∈ special, specialRate p * Real.log p = value) :
    (value : EReal) ≤ liminf (fun k : ℕ =>
      let n := scale k
      masterIntContent (V n) (primeWindow X⁻¹ n) 0 n) atTop := by
  classical
  let a := X⁻¹
  have ha : 0 < a := inv_pos.mpr hX
  have hXa : 1 / a = X := by simp [a, one_div]
  have hWa (n p : ℕ) : (p : ℝ) ≤ (n : ℝ) / a ↔ (p : ℝ) ≤ (n : ℝ) * X := by
    simp only [a, div_inv_eq_mul]
  obtain ⟨L, Berr, hL, hBerr, hBulk⟩ := hBulk
  obtain ⟨E, C, Cbad, hC, hCbad, hExceptional⟩ := hExceptional
  let L' := max L E
  let Cbad' := max Cbad C₀
  let R := 1 + Real.log (max 1 X) / Real.log 2
  let C' := max C (C₀ * R)
  let bulkBad (n : ℕ) : Finset ℕ := (bad n).filter fun (p : ℕ) => L' * (n : ℝ) < (p : ℝ)^2
  have hBadNonneg : 0 ≤ Cbad' := hCbad.trans (le_max_left _ _)
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  let score (n p : ℕ) (w : ℝ) : Prop :=
    (p ∈ bulkBad n → |w| ≤ Cbad' * n) ∧
    (p ∉ bulkBad n → L' * (n : ℝ) < (p : ℝ)^2 →
      |w - (n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p)^2) ∧
    ((p : ℝ)^2 ≤ L' * (n : ℝ) → |w| * Real.log p ≤ C' * ((n : ℝ) * Real.log ((n : ℝ) + 1))) ∧
    ((∃ k, scale k = n) → (w : EReal) ≤ valE (intValQ (V n p)))
  have hLog (n p : ℕ) (hp : p.Prime) (hsp : p ∉ special) (hw : (p : ℝ) ≤ (n : ℝ) / a) :
      ∃ w : ℝ, score n p w := by
    letI : Fact p.Prime := ⟨hp⟩
    have hW := (hWa n p).mp hw
    have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by
      rw [hz, Nat.cast_zero, zero_mul] at hW
      exact (not_le_of_gt (Nat.cast_pos.mpr hp.pos)) hW
    have hNlog : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have below {s : ℕ} {w : ℤ} (h : (w : WithTop ℤ) ≤ V s p) :
        ((w : ℝ) : EReal) ≤ valE (intValQ (V s p)) := by
      simpa only [Function.comp_apply, valE_int] using valE_int_monotone h
    by_cases hs : ∃ k, scale k = n
    · obtain ⟨k, rfl⟩ := hs
      by_cases hsmall : (p : ℝ)^2 ≤ L' * (scale k : ℝ)
      · obtain ⟨w, hv, hlog, _⟩ := hExceptional k p hn hsp hW
        refine ⟨(w : ℝ), ?_, ?_, fun _ => hlog.trans ?_, fun _ => below hv⟩
        · exact fun hm => (not_lt_of_ge hsmall (Finset.mem_filter.mp hm).2).elim
        · exact fun _ hlt => (not_lt_of_ge hsmall hlt).elim
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hNlog
      · have hlarge := lt_of_not_ge hsmall
        by_cases hb : p ∈ bad (scale k)
        · have hm : p ∈ bulkBad (scale k) := Finset.mem_filter.mpr ⟨hb, hlarge⟩
          obtain ⟨w, hv, _, hlin⟩ := hExceptional k p hn hsp hW
          have hElarge := ((mul_le_mul_of_nonneg_right (le_max_right L E)
            (Nat.cast_nonneg (α := ℝ) (scale k))).trans_lt hlarge)
          refine ⟨(w : ℝ), fun _ => (hlin hElarge).trans ?_, fun hh _ => (hh hm).elim,
            fun h => (hsmall h).elim, fun _ => below hv⟩
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
        · have hLbulk : L * (scale k : ℝ) < (p : ℝ)^2 :=
            (mul_le_mul_of_nonneg_right (le_max_left L E) (Nat.cast_nonneg (scale k))).trans_lt hlarge
          obtain ⟨w, hv, hread⟩ := hBulk k p hn hsp hb hLbulk hW
          exact ⟨(w : ℝ), fun hm => (hb (Finset.mem_filter.mp hm).1).elim, fun _ _ => hread,
            fun h => (hsmall h).elim, fun _ => below hv⟩
    · let w := (n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / n)
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpos : 0 < (p : ℝ) / n := div_pos (Nat.cast_pos.mpr hp.pos) hnR
      have hle : (p : ℝ) / n ≤ X := (div_le_iff₀ hnR).mpr (by simpa only [mul_comm (n : ℝ) X] using hW)
      have hwAbs : |w| ≤ C₀ * n := by
        dsimp only [w]
        rw [abs_mul, abs_of_nonneg hnR.le, mul_comm C₀]
        exact mul_le_mul_of_nonneg_left (hΦ _ _ hpos hle) hnR.le
      refine ⟨w, fun _ => hwAbs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnR.le),
        fun _ _ => ?_, ?_, fun h => (hs h).elim⟩
      · change |w - w| ≤ _
        rw [sub_self, abs_zero]
        positivity
      intro _
      have hP := guarded_prime_log_window (le_max_left 1 X) hn hp
        (hW.trans (mul_le_mul_of_nonneg_left (le_max_right 1 X) hnR.le))
      calc
        _ ≤ (C₀ * (n : ℝ)) * (R * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul hwAbs hP (Real.log_natCast_nonneg p) (mul_nonneg hC₀ hnR.le)
        _ = (C₀ * R) * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hNlog
  let cp (n p : ℕ) : ℝ := if h : p.Prime ∧ p ∉ special ∧ (p : ℝ) ≤ (n : ℝ) / a then
    Classical.choose (hLog n p h.1 h.2.1 h.2.2) else specialScore n p
  have hcp (n p : ℕ) (hp : p.Prime) (hs : p ∉ special) (hw : (p : ℝ) ≤ (n : ℝ) / a) :
      score n p (cp n p) := by
    have h : p.Prime ∧ p ∉ special ∧ (p : ℝ) ≤ (n : ℝ) / a := ⟨hp, hs, hw⟩
    simpa only [cp, dite_eq_left h] using Classical.choose_spec (hLog n p hp hs hw)
  have hcpSpecial (n p : ℕ) (hp : p ∈ special) : cp n p = specialScore n p := by
    simp [cp, hp]
  have hBulkMass (n : ℕ) : ∑ p ∈ bulkBad n, Real.log (p : ℝ) ≤ K * Real.log ((n : ℝ) + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => Real.log_natCast_nonneg p)).trans (hMass n)
  obtain ⟨_, hLimit⟩ := ur_prime_limit_bad M ha cells
    (C₀ := C₀) (fun r _ x hx h => hΦ r x hx (by simpa only [hXa] using h))
    cp special specialRate hSpecialPrime hConductor
    (fun p hp => (hSpecialRate p hp).congr fun n => by rw [hcpSpecial n p hp])
    ∅ (by simp) (lt_of_lt_of_le hL (le_max_left _ _)) hC' hBerr
    bulkBad hBadNonneg hBulkMass
    (fun n p hp hb hs hw => (hcp n p hp hs hw).1 hb)
    (fun n p hp hs _ hb hlarge hw => (hcp n p hp hs hw).2.1 hb hlarge)
    (fun n p hp hs hsmall hw => (hcp n p hp hs hw).2.2.1 (by simpa using hsmall))
  rw [hXa, hEval] at hLimit
  have hAt := hLimit.comp hscale
  apply master_liminf_of_eventual_lower _ value
  intro ε hε
  filter_upwards [hAt.eventually (Ioi_mem_nhds (sub_lt_self value hε))] with k hk
  refine (EReal.coe_le_coe_iff.mpr hk.le).trans ?_
  dsimp only [Function.comp_def] at *
  unfold contentSum
  apply masterIntContent_lower
  intro p hp
  obtain ⟨hprime, hwindow⟩ := (mem_primeWindow ha (scale k) p).mp hp
  by_cases hS : p ∈ special
  · rw [hcpSpecial _ _ hS]
    exact hSpecialBelow k p hS ((hWa _ _).mp hwindow)
  · exact (hcp (scale k) p hprime hS hwindow).2.2.2 ⟨k, rfl⟩

#print axioms guarded_formula_content

end CatalanCore.Uniform.Content.Generic.UR
