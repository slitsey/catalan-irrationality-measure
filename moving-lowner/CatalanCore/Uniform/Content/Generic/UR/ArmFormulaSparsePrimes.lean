module

public import CatalanCore.Uniform.Content.Generic.UR.ArmBulkBoundStatement
public import CatalanCore.Uniform.Content.Generic.UR.ArmC04EntryPrice

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private def seamFactor (q : ℚ) (offset n k : ℕ) : ℕ :=
  max 1 (q.num * (n : ℤ) + (k : ℤ) - (offset : ℤ)).natAbs

private theorem seamFactor_bound {q : ℚ} {offset n k A : ℕ}
    (hq : q.num.natAbs ≤ A) (hk : k ∈ range (2 * offset + 1)) :
    seamFactor q offset n k ≤ (A + offset + 1) * (n + 1) := by
  have hk' := Finset.mem_range.mp hk
  have hz : ((k : ℤ) - (offset : ℤ)).natAbs ≤ offset := by
    have ha : -(offset : ℤ) ≤ (k : ℤ) - offset := by omega
    have hb : (k : ℤ) - offset ≤ (offset : ℤ) := by omega
    have hc := abs_le.mpr ⟨ha, hb⟩
    exact_mod_cast (show (((k : ℤ) - offset).natAbs : ℤ) ≤ (offset : ℤ) by
      simpa only [Int.natCast_natAbs] using hc)
  unfold seamFactor
  rw [add_sub_assoc]
  apply max_le (Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.succ_pos n)))
  calc
    _ ≤ (q.num * (n : ℤ)).natAbs + ((k : ℤ) - offset).natAbs := Int.natAbs_add_le _ _
    _ ≤ A * n + offset := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul_right n hq) hz
    _ ≤ _ := by
      rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

private theorem log_prime_factors_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  have hProd : (∏ p ∈ n.primeFactors, p) ≤ n :=
    Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have hPos : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne'),
    ← Nat.cast_prod]
  exact Real.log_le_log (by simpa only [Nat.cast_prod] using hPos) (by exact_mod_cast hProd)

/-- A fixed finite set of affine seam offsets has logarithmic total prime mass. -/
theorem armFormulaBad_log_mass (D : TranslatedArmDesign) (M : TranslatedArmMode) (offset : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∑ p ∈ armFormulaBad D M offset n, Real.log (p : ℝ)) ≤ C * Real.log ((n : ℝ) + 1) := by
  classical
  let S := armModeSeams D M
  let A := S.sup (fun q => q.num.natAbs)
  let H := A + offset + 1
  let N := S.card * (2 * offset + 1) + 1
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H from by dsimp [H]; omega)
  have hC : 0 ≤ 1 + Real.log (H : ℝ) / Real.log 2 := by
    have := Real.log_nonneg hH
    positivity
  refine ⟨(N : ℝ) * (1 + Real.log (H : ℝ) / Real.log 2), by positivity, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [armFormulaBad, hn]
  have hn₀ := Nat.pos_of_ne_zero hn
  let P := n * ∏ q ∈ S, ∏ k ∈ range (2 * offset + 1), seamFactor q offset n k
  have hP : 0 < P := by
    apply Nat.mul_pos hn₀
    apply Finset.prod_pos
    intro q _
    exact Finset.prod_pos fun k _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hsub : armFormulaBad D M offset n ⊆ P.primeFactors := by
    intro p hp
    rw [armFormulaBad, if_neg hn, mem_union] at hp
    rcases hp with h | h
    · have hd := Nat.dvd_of_mem_primeFactors h
      exact (Nat.prime_of_mem_primeFactors h).mem_primeFactors (dvd_mul_of_dvd_left hd _) hP.ne'
    · obtain ⟨q, hq, hq'⟩ := mem_biUnion.mp h
      obtain ⟨k, hk, hh⟩ := mem_biUnion.mp hq'
      have hp' := Nat.prime_of_mem_primeFactors hh
      have h₀ : (q.num * (n : ℤ) + (k : ℤ) - (offset : ℤ)).natAbs ≠ 0 := by
        intro hz
        simp [hz] at hh
      have hf : p ∣ seamFactor q offset n k := by
        simpa [seamFactor, max_eq_right (Nat.succ_le_of_lt (Nat.pos_of_ne_zero h₀))] using
          Nat.dvd_of_mem_primeFactors hh
      have hk' := hf.trans (Finset.dvd_prod_of_mem (seamFactor q offset n) hk)
      have hq'' := hk'.trans (Finset.dvd_prod_of_mem
        (fun a => ∏ j ∈ range (2 * offset + 1), seamFactor a offset n j) hq)
      exact hp'.mem_primeFactors (dvd_mul_of_dvd_right hq'' _) hP.ne'
  have hpBound : P ≤ (H * (n + 1)) ^ N := by
    calc
      P ≤ (H * (n + 1)) * ∏ q ∈ S, ∏ _k ∈ range (2 * offset + 1), H * (n + 1) := by
        refine Nat.mul_le_mul ?_ (Finset.prod_le_prod fun q hq => ?_)
        · calc
            n ≤ n + 1 := Nat.le_succ _
            _ ≤ H * (n + 1) := Nat.le_mul_of_pos_left _ (by dsimp [H]; omega)
        · exact Finset.prod_le_prod fun k hk =>
            seamFactor_bound (Finset.le_sup (f := fun a : ℚ => a.num.natAbs) hq) hk
      _ = (H * (n + 1)) ^ N := by
        simp only [Finset.prod_const, Finset.card_range]
        rw [← pow_mul, mul_comm (2 * offset + 1) S.card]
        exact (pow_succ' _ _).symm
  have hLog : Real.log ((H * (n + 1) : ℕ) : ℝ) ≤
      (1 + Real.log (H : ℝ) / Real.log 2) * Real.log ((n : ℝ) + 1) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn₂ : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
      linarith
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hn₂)
      (div_nonneg (Real.log_nonneg hH) hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hmul
    have hCast : ((H * (n + 1) : ℕ) : ℝ) = (H : ℝ) * ((n : ℝ) + 1) := by push_cast; rfl
    rw [hCast, Real.log_mul (by linarith) (by positivity)]
    calc
      _ ≤ Real.log (H : ℝ) / Real.log 2 * Real.log ((n : ℝ) + 1) +
          Real.log ((n : ℝ) + 1) := add_le_add hmul le_rfl
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ P.primeFactors, Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ Real.log (P : ℝ) := log_prime_factors_le hP
    _ ≤ Real.log ((((H * (n + 1)) ^ N : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hP) (by exact_mod_cast hpBound)
    _ ≤ _ := by
      rw [Nat.cast_pow, Real.log_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg N)

#print axioms armFormulaBad_log_mass

end CatalanCore.Uniform.Content.Generic.UR
