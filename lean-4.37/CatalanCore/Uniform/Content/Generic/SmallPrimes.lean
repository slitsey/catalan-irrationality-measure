module

public import CatalanCore.Uniform.Content.Generic.PrimeSums

@[expose] public section

/-! # C04: small and excluded primes cost `o(n²)`

The exceptional-set hypothesis of `prime_sum_to_integral_tail` (C03) is
`(M n + C₀) · (Σ_{p ∈ E n} log p) / n → 0`, with `|w n p| ≤ n · M n` on `E n`.  This module
discharges it for the exceptional sets the content rows have:

* a fixed finite prime set `F` (bad primes of a description, the primes dividing the numerator or
  denominator of `z` and `z - 1`, `p = 3` where excluded): `fixed_set_cost`;
* the small primes `p² ≤ L n` (`smallPrimes L n`, `mem_smallPrimes`): their log-sum is
  `θ(√(L n)) ≤ log 4 · √L · √n` (`smallPrimes_sum_le`, Chebyshev `theta_le_linear`);
* any `E n` contained in the union `F ∪ smallPrimes L n` (`exceptional_cost_o_n`);
* the standard per-prime bound `c_p ≤ C n log n / log p` (the price `c_p log p ≤ C n log n`):
  `small_and_excluded_primes_o_n2` produces `M n = (C / log 2) log (n+1)` with `hM`, `hwE` and `hE`
  all at once, and `prime_sum_to_integral_small_excluded` is C03's tail theorem with the cost
  hypothesis discharged.

In the `n⁻²` price scale the cost is `≤ C n log n · θ(√(L n)) + O(n log n) |F| = o(n²)`.
Reuses `Zeta5.Sum.theta_le_linear` and `Generic.prime_sum_to_integral_tail`.  Nothing existing is
edited. -/

set_option linter.deprecated false

open Filter Finset Set MeasureTheory
open scoped Topology

namespace CatalanCore.Uniform.Content.Generic

open CatalanCore.Zeta5.Sum CatalanCore.Zeta5.Content

/-- The small primes `p² ≤ L n`: the primes `p ≤ ⌊√(L n)⌋`. -/
noncomputable def smallPrimes (L : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊Real.sqrt (L * n)⌋₊).filter Nat.Prime

/-- Membership: `p ∈ smallPrimes L n ↔ p` prime and `p² ≤ L n`. -/
lemma mem_smallPrimes {L : ℝ} (hL : 0 ≤ L) (n p : ℕ) :
    p ∈ smallPrimes L n ↔ p.Prime ∧ (p : ℝ) ^ 2 ≤ L * n := by
  have hLn : 0 ≤ L * (n : ℝ) := mul_nonneg hL (Nat.cast_nonneg n)
  unfold smallPrimes
  rw [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    refine ⟨hp, ?_⟩
    have h1 := (Nat.le_floor_iff (Real.sqrt_nonneg _)).1 h
    exact (Real.le_sqrt (Nat.cast_nonneg _) hLn).1 h1
  · rintro ⟨hp, h⟩
    refine ⟨⟨hp.pos, ?_⟩, hp⟩
    exact (Nat.le_floor_iff (Real.sqrt_nonneg _)).2 ((Real.le_sqrt (Nat.cast_nonneg _) hLn).2 h)

/-- Every small prime is a prime. -/
lemma prime_of_mem_smallPrimes {L : ℝ} {n p : ℕ} (h : p ∈ smallPrimes L n) : p.Prime :=
  (Finset.mem_filter.1 h).2

/-- The log-sum of the small primes is `θ(√(L n)) ≤ log 4 · √L · √n` (Chebyshev). -/
lemma smallPrimes_sum_le {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    ∑ p ∈ smallPrimes L n, Real.log (p : ℝ) ≤ Real.log 4 * Real.sqrt L * Real.sqrt n := by
  have h1 : ∑ p ∈ smallPrimes L n, Real.log (p : ℝ) = Chebyshev.theta (Real.sqrt (L * n)) := rfl
  rw [h1]
  have h2 := theta_le_linear (y := Real.sqrt (L * n)) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul hL] at h2 ⊢
  linarith

/-- A fixed finite exceptional set: if `(M n + C₀)/n → 0` the cost tends to `0`. -/
theorem fixed_set_cost (F : Finset ℕ) (C₀ : ℝ) (M : ℕ → ℝ)
    (hM : Tendsto (fun n : ℕ => (M n + C₀) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (M n + C₀) * (∑ p ∈ F, Real.log (p : ℝ)) / n) atTop (𝓝 0) := by
  have h := hM.const_mul (∑ p ∈ F, Real.log (p : ℝ))
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  ring

/-- **Union form.**  `E n ⊆ F ∪ smallPrimes L n` eventually and `(M n + C₀)/√n → 0` (true for
`M n = O(log n)`) give C03's cost hypothesis `(M n + C₀) Σ_{E n} log p / n → 0`. -/
theorem exceptional_cost_o_n (F : Finset ℕ) {L C₀ : ℝ} (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀)
    (E : ℕ → Finset ℕ) (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n)
    (hEsub : ∀ᶠ n : ℕ in atTop, E n ⊆ F ∪ smallPrimes L n)
    (hMs : Tendsto (fun n : ℕ => (M n + C₀) / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (M n + C₀) * (∑ p ∈ E n, Real.log (p : ℝ)) / n) atTop (𝓝 0) := by
  set s : ℝ := ∑ p ∈ F, Real.log (p : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set c : ℝ := s + Real.log 4 * Real.sqrt L with hc
  have hc0 : 0 ≤ c := by
    have := Real.sqrt_nonneg L
    positivity
  have h2 := hMs.const_mul c
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · refine Eventually.of_forall (fun n => ?_)
    exact div_nonneg (mul_nonneg (add_nonneg (hM n) hC₀)
      (Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p))) (Nat.cast_nonneg n)
  · filter_upwards [hEsub, eventually_ge_atTop 1] with n hE hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have hsq1 : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact hn1)
    have hunion := Finset.sum_union_inter (s₁ := F) (s₂ := smallPrimes L n)
      (f := fun p : ℕ => Real.log (p : ℝ))
    have hinter : 0 ≤ ∑ p ∈ F ∩ smallPrimes L n, Real.log (p : ℝ) :=
      Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
    have hsp := smallPrimes_sum_le hL n
    have hsub : ∑ p ∈ E n, Real.log (p : ℝ) ≤ ∑ p ∈ F ∪ smallPrimes L n, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hE (fun p _ _ => Real.log_natCast_nonneg p)
    have hS : ∑ p ∈ E n, Real.log (p : ℝ) ≤ c * Real.sqrt n := by
      have e1 : s * 1 ≤ s * Real.sqrt n := mul_le_mul_of_nonneg_left hsq1 hs0
      have e2 : c * Real.sqrt n = s * Real.sqrt n + Real.log 4 * Real.sqrt L * Real.sqrt n := by
        rw [hc]; ring
      linarith
    have hM0 : 0 ≤ M n + C₀ := add_nonneg (hM n) hC₀
    have e : (M n + C₀) / Real.sqrt n * Real.sqrt n = M n + C₀ := div_mul_cancel₀ _ hsq.ne'
    have key : c * ((M n + C₀) / Real.sqrt n) * (n : ℝ) = (M n + C₀) * (c * Real.sqrt n) := by
      calc c * ((M n + C₀) / Real.sqrt n) * (n : ℝ)
          = c * ((M n + C₀) / Real.sqrt n) * (Real.sqrt n * Real.sqrt n) := by rw [hsn]
        _ = c * ((M n + C₀) / Real.sqrt n * Real.sqrt n) * Real.sqrt n := by ring
        _ = (M n + C₀) * (c * Real.sqrt n) := by rw [e]; ring
    rw [div_le_iff₀ hn0, key]
    exact mul_le_mul_of_nonneg_left hS hM0

/-- The standard per-prime bound: `M n = (C / log 2) · log (n+1)`. -/
noncomputable def valM (C : ℝ) (n : ℕ) : ℝ := C / Real.log 2 * Real.log ((n : ℝ) + 1)

lemma valM_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ valM C n := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  unfold valM
  positivity

/-- `log (n+1)/√n → 0`. -/
lemma tendsto_log_succ_div_sqrt :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.sqrt n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log (Real.sqrt (n : ℝ)) / Real.sqrt n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h3 := (h2.const_mul (Real.log 2)).add (h1.const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · refine Eventually.of_forall (fun n => ?_)
    exact div_nonneg (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith))
      (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hl : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + 2 * Real.log (Real.sqrt n) := by
      have a1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * n) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hn0.ne'] at a1
      rw [Real.log_sqrt hn0.le]
      linarith
    calc Real.log ((n : ℝ) + 1) / Real.sqrt n
        ≤ (Real.log 2 + 2 * Real.log (Real.sqrt n)) / Real.sqrt n :=
          div_le_div_of_nonneg_right hl hsq.le
      _ = Real.log 2 * (1 / Real.sqrt n) + 2 * (Real.log (Real.sqrt n) / Real.sqrt n) := by ring

/-- `(valM C n + C₀)/√n → 0`. -/
lemma valM_tendsto (C C₀ : ℝ) :
    Tendsto (fun n : ℕ => (valM C n + C₀) / Real.sqrt n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h := ((tendsto_log_succ_div_sqrt).const_mul (C / Real.log 2)).add (h2.const_mul C₀)
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr (fun n => ?_)
  unfold valM
  ring

/-- **C04 (`small_and_excluded_primes_o_n2`).**  Fixed finite prime sets and the primes
`p² ≤ L n` cost `o(n²)`.  Let `E n ⊆ F ∪ smallPrimes L n` for a finite set `F` of primes, and let
the weights on `E n` obey the valuation bound `c_p ≤ C n log n / log p`, i.e.
`|w n p| log p ≤ C n log (n+1)`.  Then `M n = (C/log 2) log (n+1)` satisfies all of C03's
exceptional-set hypotheses: `0 ≤ M n`, `|w n p| ≤ n M n` on `E n`, and
`(M n + C₀)(Σ_{E n} log p)/n → 0`; the last is `≤ (C n log n θ(√(L n)) + O(n log n)|F|)/n²`. -/
theorem small_and_excluded_primes_o_n2 (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {L C C₀ : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (w : ℕ → ℕ → ℝ) (E : ℕ → Finset ℕ)
    (hEsub : ∀ n, E n ⊆ F ∪ smallPrimes L n)
    (hval : ∀ n, ∀ p ∈ E n, |w n p| * Real.log (p : ℝ) ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    (∀ n, 0 ≤ valM C n) ∧ (∀ n, ∀ p ∈ E n, |w n p| ≤ n * valM C n) ∧
      Tendsto (fun n : ℕ => (valM C n + C₀) * (∑ p ∈ E n, Real.log (p : ℝ)) / n)
        atTop (𝓝 0) := by
  refine ⟨valM_nonneg hC, ?_, exceptional_cost_o_n F hL hC₀ E (valM C) (valM_nonneg hC)
    (Eventually.of_forall hEsub) (valM_tendsto C C₀)⟩
  intro n p hp
  have hpp : p.Prime := by
    rcases Finset.mem_union.1 (hEsub n hp) with h | h
    · exact hF p h
    · exact prime_of_mem_smallPrimes h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hpp.two_le)
  have h3 : |w n p| * Real.log 2 ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1)) :=
    (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)).trans (hval n p hp)
  have h4 : |w n p| ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1)) / Real.log 2 :=
    (le_div_iff₀ h2).2 h3
  have h5 : C * ((n : ℝ) * Real.log ((n : ℝ) + 1)) / Real.log 2
      = n * valM C n := by
    unfold valM
    ring
  linarith

/-- **C03 tail theorem with its exceptional-set cost discharged by C04.**  The weights are
`p H(n/p)` off `E n ⊆ F ∪ smallPrimes L n`, and on `E n` they obey `c_p ≤ C n log n / log p`:
`n⁻² Σ_{p ≤ n/a, p ≡ r} w n p log p → φ(q)⁻¹ ∫_{x > a} H(x) x⁻³ dx`. -/
theorem prime_sum_to_integral_small_excluded (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r)
    {H : ℝ → ℝ} {a C₀ : ℝ} (ha : 0 < a)
    (hcell : ∀ B, a ≤ B → ∃ S : Finset ℝ, CellCont H S a B)
    (hbd : ∀ x, a ≤ x → |H x| ≤ C₀ * x)
    (w : ℕ → ℕ → ℝ) (E : ℕ → Finset ℕ) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hw : ∀ n p : ℕ, p.Prime → (p : ZMod q) = r → (p : ℝ) ≤ n / a → p ∉ E n →
      w n p = p * H ((n : ℝ) / p))
    (hEsub : ∀ n, E n ⊆ F ∪ smallPrimes L n)
    (hval : ∀ n, ∀ p ∈ E n, |w n p| * Real.log (p : ℝ) ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    IntegrableOn (fun x => H x / x ^ 3) (Ioi a) ∧
      Tendsto (psumTail q r w a) atTop
        (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in Ioi a, H x / x ^ 3)) := by
  have hC₀ : 0 ≤ C₀ := by
    have := hbd a le_rfl
    nlinarith [abs_nonneg (H a)]
  obtain ⟨hM, hwE, hE⟩ := small_and_excluded_primes_o_n2 F hF hL hC hC₀ w E hEsub hval
  exact prime_sum_to_integral_tail q hr ha hcell hbd w E (valM C) hM hw hwE hE

end CatalanCore.Uniform.Content.Generic

#print axioms CatalanCore.Uniform.Content.Generic.smallPrimes_sum_le
#print axioms CatalanCore.Uniform.Content.Generic.fixed_set_cost
#print axioms CatalanCore.Uniform.Content.Generic.exceptional_cost_o_n
#print axioms CatalanCore.Uniform.Content.Generic.small_and_excluded_primes_o_n2
#print axioms CatalanCore.Uniform.Content.Generic.prime_sum_to_integral_small_excluded
