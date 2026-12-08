module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedFormulaContent
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityWF
import CatalanCore.Uniform.Content.Generic.UR.GuardedDensitySparse

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set MeasureTheory Finset
open scoped Topology

section

variable (profileContentCellData : ∀ E : GExpr, CellData E.cont)
include profileContentCellData

/-- CT01a. The class-indexed comparison theorem, the one new structural step of CT01. It combines
the class limit of `guarded_formula_content` with the uniform and sparse comparison of
`master_liminf_of_density`, both from `WFCore`. -/
theorem class_liminf_of_template (M : ℕ) [NeZero M] (scale : ℕ → ℕ)
    (hscale : Tendsto scale atTop atTop) {X : ℚ} (hX : 0 < X) (E : ℕ → GExpr)
    (hWF : ∀ u < M, Nat.Coprime u M → (E u).WFCore X)
    (V : ℕ → ℕ → WithTop ℤ) (special : Finset ℕ) (hSpecialPrime : ∀ p ∈ special, p.Prime)
    (hConductor : ∀ p, p.Prime → p ∣ M → p ∈ special)
    (specialScore : ℕ → ℕ → ℝ) (specialRate : ℕ → ℝ)
    (hSpecialRate : ∀ p ∈ special,
      Tendsto (fun n : ℕ => specialScore n p / (n : ℝ) ^ 2) atTop (𝓝 (specialRate p)))
    (hSpecialBelow : ∀ k p, p ∈ special → (p : ℝ) ≤ (scale k : ℝ) * (X : ℝ) →
      (specialScore (scale k) p : EReal) ≤ valE (intValQ (V (scale k) p)))
    (bad : ℕ → Finset ℕ) {K : ℝ}
    (hMass : ∀ n, ∑ p ∈ bad n, Real.log (p : ℝ) ≤ K * Real.log ((n : ℝ) + 1))
    {Lb : ℝ} (hLb : 0 < Lb)
    (hBelow : ∀ k p, p.Prime → p ∉ special → p ∉ bad (scale k) →
      Lb * (scale k : ℝ) < (p : ℝ) ^ 2 → (p : ℝ) ≤ (scale k : ℝ) * (X : ℝ) →
        ((E (p % M)).disc (scale k) p : EReal) ≤ valE (intValQ (V (scale k) p)))
    (hExceptional : GuardedFormulaExceptional scale (X : ℝ) special V)
    {value : ℝ}
    (hEval : (M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, ∫ x in Ioo 0 (X : ℝ), (E r.val).cont x) +
      ∑ p ∈ special, specialRate p * Real.log p = value) :
    (value : EReal) ≤ liminf (fun k : ℕ =>
      masterIntContent (V (scale k)) (primeWindow ((X : ℝ))⁻¹ (scale k)) 0 (scale k)) atTop := by
  classical
  let a := ((X : ℝ))⁻¹
  have ha : 0 < a := inv_pos.mpr (Rat.cast_pos.mpr hX)
  have hXa : 1 / a = (X : ℝ) := by simp [a]
  have hWa (n p : ℕ) : (p : ℝ) ≤ (n : ℝ) / a ↔ (p : ℝ) ≤ (n : ℝ) * (X : ℝ) := by
    simp only [a, div_inv_eq_mul]
  let Φ (r : ZMod M) := (E r.val).cont
  have coprime_of_unit (r : ZMod M) (hr : IsUnit r) : Nat.Coprime r.val M := by
    apply (ZMod.isUnit_iff_coprime r.val M).mp
    simpa only [ZMod.natCast_zmod_val] using hr
  let wf (r : ZMod M) (hr : IsUnit r) : (E r.val).WFCore X :=
    hWF r.val (ZMod.val_lt r) (coprime_of_unit r hr)
  have prime_unit (p : ℕ) (hp : p.Prime) (hsp : p ∉ special) :
      IsUnit (p : ZMod M) :=
    (ZMod.isUnit_iff_coprime p M).mpr
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd => hsp (hConductor p hp hdvd))
  let U := unitClasses M
  let bound (r : ZMod M) := if hr : IsUnit r then (wf r hr).envelope.continuumBound else 0
  let C₀ := ∑ r ∈ U, bound r
  have bound_nonneg (r : ZMod M) : 0 ≤ bound r := by
    by_cases hr : IsUnit r
    · simpa only [bound, dite_eq_left hr] using (wf r hr).envelope.continuum_nonneg
    · simp only [bound, dite_eq_right hr, le_refl]
  have hΦ (r : ZMod M) (hr : IsUnit r) (x : ℝ) (hx : 0 < x) (hxX : x ≤ 1 / a) :
      |Φ r x| ≤ C₀ := by
    have h := (wf r hr).envelope.continuum x hx (hXa ▸ hxX)
    calc
      |Φ r x| ≤ bound r := by simpa only [Φ, bound, dite_eq_left hr] using h
      _ ≤ C₀ := Finset.single_le_sum (fun i _ => bound_nonneg i) ((mem_unitClasses M r).mpr hr)
  obtain ⟨Lₑ, C, Cbad, hC, hCbad, hExceptional⟩ := hExceptional
  let L := max Lb Lₑ
  have hL : 0 < L := hLb.trans_le (le_max_left _ _)
  let bulkBad (n : ℕ) := (bad n).filter fun (p : ℕ) => L * (n : ℝ) < (p : ℝ)^2
  let good (n p : ℕ) := p ∉ bad n ∧ L * (n : ℝ) < (p : ℝ)^2
  let acceptable (n p : ℕ) (w : ℝ) :=
    (|w| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) ∧
    (L * (n : ℝ) < (p : ℝ)^2 → |w| ≤ Cbad * n) ∧
    ((∃ k, scale k = n) → (w : EReal) ≤ valE (intValQ (V n p)))
  have admissible (n p : ℕ) (hp : p.Prime) (hsp : p ∉ special) (hw : (p : ℝ) ≤ (n : ℝ) / a) :
      ∃ w, acceptable n p w := by
    have hw' := (hWa n p).mp hw
    have hn : 0 < n := Nat.pos_of_ne_zero fun hz => by
      rw [hz, Nat.cast_zero, zero_mul] at hw'
      exact (not_le_of_gt (Nat.cast_pos.mpr hp.pos)) hw'
    by_cases hs : ∃ k, scale k = n
    · obtain ⟨k, rfl⟩ := hs
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨w, hwV, hwC, hwBad⟩ := hExceptional k p hn hsp hw'
      refine ⟨(w : ℝ), hwC, fun h => hwBad ?_, fun _ => ?_⟩
      · exact (mul_le_mul_of_nonneg_right (le_max_right Lb Lₑ) (Nat.cast_nonneg _)).trans_lt h
      · simpa only [Function.comp_apply, valE_int] using valE_int_monotone hwV
    · refine ⟨0, ?_, ?_, fun h => (hs h).elim⟩
      · rw [abs_zero, zero_mul]
        exact mul_nonneg hC (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      · intro _
        rw [abs_zero]
        exact mul_nonneg hCbad (Nat.cast_nonneg _)
  let exc (n p : ℕ) : ℝ :=
    if h : p.Prime ∧ p ∉ special ∧ (p : ℝ) ≤ (n : ℝ) / a
    then Classical.choose (admissible n p h.1 h.2.1 h.2.2) else 0
  have exc_ok (n p : ℕ) (hp : p.Prime) (hsp : p ∉ special) (hw : (p : ℝ) ≤ (n : ℝ) / a) :
      acceptable n p (exc n p) := by
    have h : p.Prime ∧ p ∉ special ∧ (p : ℝ) ≤ (n : ℝ) / a := ⟨hp, hsp, hw⟩
    simpa only [exc, dite_eq_left h] using Classical.choose_spec (admissible n p h.1 h.2.1 h.2.2)
  -- Price the exceptional primes directly and integrate the exact bulk density.
  let ref (n p : ℕ) : ℝ :=
    if p ∈ special then specialScore n p else
      if good n p then (n : ℝ) * Φ (p : ZMod M) ((p : ℝ) / n) else exc n p
  have hMass' (n : ℕ) : ∑ p ∈ bulkBad n, Real.log (p : ℝ) ≤ K * Real.log ((n : ℝ) + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => Real.log_natCast_nonneg p)).trans (hMass n)
  obtain ⟨_, hRef⟩ := ur_prime_limit_bad M ha (fun r _ => profileContentCellData (E r.val))
    hΦ ref special specialRate hSpecialPrime hConductor
    (fun p hp => (hSpecialRate p hp).congr fun n => by simp [ref, hp])
    ∅ (by simp) hL hC (Berr := 0) le_rfl bulkBad hCbad hMass'
    (by
      intro n p hp hb hs hw
      have hg : ¬ good n p := fun hg => hg.1 (Finset.mem_filter.mp hb).1
      simpa only [ref, ite_eq_right hs, ite_eq_right hg] using
        (exc_ok n p hp hs hw).2.1 (Finset.mem_filter.mp hb).2)
    (by
      intro n p _ hs _ hb hl _
      have hg : good n p := ⟨fun h => hb (Finset.mem_filter.mpr ⟨h, hl⟩), hl⟩
      simp [ref, hs, hg, Φ])
    (by
      intro n p hp hs he hw
      have hl : (p : ℝ)^2 ≤ L * (n : ℝ) := by simpa using he
      have hg : ¬ good n p := fun hg => (not_lt_of_ge hl) hg.2
      simpa only [ref, ite_eq_right hs, ite_eq_right hg] using (exc_ok n p hp hs hw).1)
  rw [hXa, hEval] at hRef
  -- Restore the discrete read in each unit class using its sparse comparison.
  let δ (r : ZMod M) (n p : ℕ) : ℝ :=
    if (p : ZMod M) = r ∧ p ∉ special ∧ p ∉ bad n then
      (E r.val).disc n p - densityBulkProxy (E r.val).cont ∅ ∅ L (E r.val).disc n p
    else 0
  have hδ (r : ZMod M) (hr : r ∈ U) :
      Tendsto (contentSum a (δ r)) atTop (𝓝 0) := by
    have wr := wf r ((mem_unitClasses M r).mp hr)
    apply contentSum_tendsto_zero_of_compact_comparison_sparse ha
      (add_nonneg wr.envelope.discrete_nonneg wr.envelope.continuum_nonneg)
    · filter_upwards [gexpr_uniform (E r.val) hX wr.envelope ∅ L] with n hn p hp
      have h := hn p (by simpa only [a, one_div] using hp)
      unfold δ
      split
      · exact h
      · rw [abs_zero]
        exact mul_nonneg (add_nonneg wr.envelope.discrete_nonneg wr.envelope.continuum_nonneg)
          (Nat.cast_nonneg _)
    · intro b hb ε hε
      obtain ⟨N, S, hS⟩ := gexpr_sparse (E r.val) wr ∅ L b hb ε hε
      refine ⟨N, S, ?_⟩
      filter_upwards [hS] with n hn
      refine ⟨hn.1, fun p hp hpb hps => ?_⟩
      have h := hn.2 p (by simpa only [a, one_div] using hp) hpb hps
      unfold δ
      split
      · exact h
      · rw [abs_zero]
        exact mul_nonneg hε.le (Nat.cast_nonneg _)
  let score (n p : ℕ) := ref n p + ∑ r ∈ U, δ r n p
  have hTotal : Tendsto (contentSum a score) atTop (𝓝 value) := by
    have hs : Tendsto (fun n => ∑ r ∈ U, contentSum a (δ r) n) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Finset.sum_const_zero] using (tendsto_finsetSum U hδ)
    have ht := hRef.add hs
    rw [add_zero] at ht
    apply ht.congr
    intro n
    simp only [contentSum, score, add_mul, Finset.sum_add_distrib, add_div,
      Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm (s := primeWindow a n) (t := U)]
  have hScore (k p : ℕ) (hp : p ∈ primeWindow a (scale k)) :
      (score (scale k) p : EReal) ≤ valE (intValQ (V (scale k) p)) := by
    obtain ⟨hpp, hpw⟩ := (mem_primeWindow ha (scale k) p).mp hp
    have hpw' := (hWa _ _).mp hpw
    by_cases hs : p ∈ special
    · simpa [score, ref, δ, hs] using hSpecialBelow k p hs hpw'
    · by_cases hg : good (scale k) p
      · have hu : (p : ZMod M) ∈ U := (mem_unitClasses M _).mpr (prime_unit p hpp hs)
        have hsum : (∑ r ∈ U, δ r (scale k) p) = δ (p : ZMod M) (scale k) p := by
          apply Finset.sum_eq_single_of_mem _ hu
          intro r _ hr
          simp [δ, Ne.symm hr]
        have hlarge : Lb * (scale k : ℝ) < (p : ℝ)^2 :=
          (mul_le_mul_of_nonneg_right (le_max_left Lb Lₑ) (Nat.cast_nonneg _)).trans_lt hg.2
        change (((ref (scale k) p + ∑ r ∈ U, δ r (scale k) p : ℝ)) : EReal) ≤ _
        rw [hsum]
        rw [show ref (scale k) p + δ (p : ZMod M) (scale k) p =
            (E (p % M)).disc (scale k) p by
          simp [ref, δ, densityBulkProxy, hs, hg, hg.1, hg.2, Φ, ZMod.val_natCast]]
        exact hBelow k p hpp hs hg.1 hlarge hpw'
      · have hzero : (∑ r ∈ U, δ r (scale k) p) = 0 := by
          apply Finset.sum_eq_zero
          intro r _
          by_cases hb : p ∈ bad (scale k)
          · simp [δ, hb]
          · have hl : ¬ L * (scale k : ℝ) < (p : ℝ)^2 := fun hl => hg ⟨hb, hl⟩
            simp [δ, densityBulkProxy, hl]
        change (((ref (scale k) p + ∑ r ∈ U, δ r (scale k) p : ℝ)) : EReal) ≤ _
        rw [hzero, add_zero]
        simpa only [ref, ite_eq_right hs, ite_eq_right hg] using
          (exc_ok (scale k) p hpp hs hpw).2.2 ⟨k, rfl⟩
  have hAt := hTotal.comp hscale
  apply master_liminf_of_eventual_lower _ value
  intro ε hε
  filter_upwards [hAt.eventually (Ioi_mem_nhds (sub_lt_self value hε))] with k hk
  refine (EReal.coe_le_coe_iff.mpr hk.le).trans ?_
  exact masterIntContent_lower (V (scale k)) (score (scale k)) _ _ (hScore k)

#print axioms class_liminf_of_template

end

end CatalanCore.Uniform.Content.Generic.UR
