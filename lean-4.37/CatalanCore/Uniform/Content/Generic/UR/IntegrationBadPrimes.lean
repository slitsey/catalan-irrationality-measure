module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationX

@[expose] public section

/-! Sparse scale-dependent exceptions to the bulk valuation comparison. -/

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set MeasureTheory
open scoped Topology

/-- Allow the bulk estimate to fail on a scale-dependent set with logarithmic total
prime weight, provided its valuations have a uniform linear bound. -/
theorem ur_prime_limit_bad (M : ℕ) [NeZero M] {a : ℝ} (ha : 0 < a)
    {Φ : ZMod M → ℝ → ℝ} (cds : ∀ r : ZMod M, IsUnit r → CellData (Φ r)) {C₀ : ℝ}
    (hbd : ∀ r : ZMod M, IsUnit r → ∀ x : ℝ, 0 < x → x ≤ 1 / a → |Φ r x| ≤ C₀)
    (cp : ℕ → ℕ → ℝ) (𝒮 : Finset ℕ) (lam : ℕ → ℝ) (h𝒮 : ∀ p ∈ 𝒮, p.Prime)
    (hdvd : ∀ p : ℕ, p.Prime → p ∣ M → p ∈ 𝒮)
    (hlam : ∀ p ∈ 𝒮, Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 (lam p)))
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {L C Berr : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hB : 0 ≤ Berr)
    (bad : ℕ → Finset ℕ) {K Cbad : ℝ} (hCb : 0 ≤ Cbad)
    (hbadMass : ∀ n, ∑ p ∈ bad n, Real.log (p : ℝ) ≤ K * Real.log ((n : ℝ) + 1))
    (hbadVal : ∀ n p : ℕ, p.Prime → p ∈ bad n → p ∉ 𝒮 → (p : ℝ) ≤ n / a →
      |cp n p| ≤ Cbad * n)
    (hbulk : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → p ∉ F → p ∉ bad n →
      L * n < (p : ℝ) ^ 2 → (p : ℝ) ≤ n / a →
      |cp n p - n * Φ (p : ZMod M) ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p) ^ 2)
    (hexc : ∀ n p : ℕ, p.Prime → p ∉ 𝒮 → (p ∈ F ∨ (p : ℝ) ^ 2 ≤ L * n) →
      (p : ℝ) ≤ n / a →
      |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    (∀ r : ZMod M, IsUnit r → IntegrableOn (fun u : ℝ => Φ r (1 / u) / u ^ 2) (Ioi a)) ∧
      Tendsto (contentSum a cp) atTop
        (𝓝 ((M.totient : ℝ)⁻¹ * (∑ r ∈ unitClasses M, (∫ x in Ioo 0 (1 / a), Φ r x)) +
          ∑ p ∈ 𝒮, lam p * Real.log (p : ℝ))) := by
  classical
  let replace (n p : ℕ) : Prop := p ∈ bad n ∧ p ∉ 𝒮 ∧ p ∉ F ∧ L * n < (p : ℝ)^2
  let cp' (n p : ℕ) : ℝ :=
    if replace n p then n * Φ (p : ZMod M) ((p : ℝ) / n) else cp n p
  have hRate : ∀ p ∈ 𝒮, Tendsto (fun n : ℕ => cp' n p / (n : ℝ)^2) atTop (𝓝 (lam p)) := by
    intro p hp
    refine (hlam p hp).congr fun n => ?_
    simp only [cp', ite_eq_right (show ¬ replace n p from fun h => h.2.1 hp)]
  have hBulk' (n p : ℕ) (hp : p.Prime) (hpS : p ∉ 𝒮) (hpF : p ∉ F)
      (hpL : L * n < (p : ℝ)^2) (hpW : (p : ℝ) ≤ n / a) :
      |cp' n p - n * Φ (p : ZMod M) ((p : ℝ) / n)| ≤ Berr * ((n : ℝ) / p)^2 := by
    by_cases h : p ∈ bad n
    · have hReplace : replace n p := ⟨h, hpS, hpF, hpL⟩
      simp only [cp', ite_eq_left hReplace, sub_self, abs_zero]
      positivity
    · have hKeep : ¬ replace n p := fun z => h z.1
      simpa only [cp', ite_eq_right hKeep] using hbulk n p hp hpS hpF h hpL hpW
  have hExc' (n p : ℕ) (hp : p.Prime) (hpS : p ∉ 𝒮)
      (hpExc : p ∈ F ∨ (p : ℝ)^2 ≤ L * n) (hpW : (p : ℝ) ≤ n / a) :
      |cp' n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have hKeep : ¬ replace n p := fun z =>
      hpExc.elim z.2.2.1 (fun h => (not_lt_of_ge h) z.2.2.2)
    simpa only [cp', ite_eq_right hKeep] using hexc n p hp hpS hpExc hpW
  obtain ⟨hInt, hLim⟩ := ur_prime_limit M ha cds hbd cp' 𝒮 lam h𝒮 hdvd hRate F hF hL hC hB hBulk' hExc'
  refine ⟨hInt, ?_⟩
  have hC₀ : 0 ≤ C₀ :=
    (abs_nonneg _).trans (hbd 1 isUnit_one (1 / a) (by positivity) le_rfl)
  let A := Cbad + C₀
  have hA : 0 ≤ A := add_nonneg hCb hC₀
  have hDiff : Tendsto (fun n : ℕ => contentSum a cp n - contentSum a cp' n) atTop (𝓝 0) := by
    have hCost : Tendsto (fun n : ℕ => (A * K) * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_log_succ_div_nat.const_mul (A * K)
    refine squeeze_zero_norm' ?_ hCost
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let W := primeWindow a n
    have hTerm (p : ℕ) (hp : p ∈ W) :
        |cp n p * Real.log p - cp' n p * Real.log p| ≤
          if replace n p then ((n : ℝ) * A) * Real.log p else 0 := by
      by_cases h : replace n p
      · obtain ⟨hpp, hpW⟩ := (mem_primeWindow ha n p).mp hp
        have hpU : IsUnit (p : ZMod M) := by
          rw [ZMod.isUnit_iff_coprime]
          exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr (fun hD => h.2.1 (hdvd p hpp hD))
        have hX₀ : 0 < (p : ℝ) / n := div_pos (Nat.cast_pos.mpr hpp.pos) hn₀
        have hX : (p : ℝ) / n ≤ 1 / a := by
          apply (div_le_iff₀ hn₀).mpr
          calc
            (p : ℝ) ≤ (n : ℝ) / a := hpW
            _ = (1 / a) * n := by ring
        have hVal := hbadVal n p hpp h.1 h.2.1 hpW
        have hΦ := mul_le_mul_of_nonneg_left (hbd (p : ZMod M) hpU _ hX₀ hX) hn₀.le
        rw [ite_eq_left h, show cp' n p = n * Φ (p : ZMod M) ((p : ℝ) / n) from ite_eq_left h,
          ← sub_mul, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg p)]
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hn₀, show (n : ℝ) * A = Cbad * n + (n : ℝ) * C₀ by
          dsimp only [A]; ring]
        exact add_le_add hVal hΦ
      · simp only [cp', ite_eq_right h, sub_self, abs_zero, le_refl]
    have hSub : W.filter (replace n) ⊆ bad n := fun p hp => (Finset.mem_filter.mp hp).2.1
    have hMass := (Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun p _ _ => Real.log_natCast_nonneg p)).trans (hbadMass n)
    rw [Real.norm_eq_abs, contentSum, contentSum, ← sub_div,
      abs_div, abs_of_pos (pow_pos hn₀ 2), ← Finset.sum_sub_distrib]
    calc
      _ ≤ (∑ p ∈ W, if replace n p then ((n : ℝ) * A) * Real.log p else 0) / (n : ℝ)^2 :=
        div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum hTerm)) (pow_nonneg hn₀.le _)
      _ = (((n : ℝ) * A) * ∑ p ∈ W.filter (replace n), Real.log (p : ℝ)) / (n : ℝ)^2 := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
      _ ≤ (((n : ℝ) * A) * (K * Real.log ((n : ℝ) + 1))) / (n : ℝ)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (mul_nonneg hn₀.le hA)) (pow_nonneg hn₀.le _)
      _ = _ := by field_simp
  have hSum := hLim.add hDiff
  rw [add_zero] at hSum
  exact hSum.congr fun n => by ring

end CatalanCore.Uniform.Content.Generic.UR
