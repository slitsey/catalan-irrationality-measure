module

public import CatalanCore.Carried.Zeta5ContentCells
public import CatalanCore.NT.Interval
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Row C03: prime sums to integrals, in a unit class, with the tail form

`psumC q r H a b R = R⁻² Σ_{R/b < p ≤ R/a, p prime, p ≡ r (q)} p · H(R/p) · log p`.

* `prime_sum_to_integral` (finite window): `H` continuous off a finite break set `S` on `[a, b]`,
  `0 < a ≤ b`, `r` a unit mod `q`: `psumC q r H a b n → (1/φ(q)) ∫_a^b H(x) x⁻³ dx` (`n : ℕ`).
* `prime_sum_to_integral_tail`: infinitely many break cells as `x = n/p → ∞` (small primes):
  `H` piecewise continuous with finitely many breaks on each `[a, B]`, `|H x| ≤ C₀ x` (the uniform
  bound `|φ_p| ≤ C₀`), the weights `w n p = p H(n/p)` off an exceptional set `E n` whose cost is
  `o(n²)`: `n⁻² Σ_{p ≤ n/a, p ≡ r} w n p log p → (1/φ(q)) ∫_{x > a} H(x) x⁻³ dx`.
  Proof: fix `B`; the primes `p > n/B` by the finite window (PNT in progressions, cell by cell);
  the primes `p ≤ n/B` cost at most `C₀ log 4 / B` (Chebyshev); let `B → ∞`.
* `reader_integration`: the same in the reader form `n⁻¹ Σ φ_p log p → (1/φ(q)) ∫ φ(u) u⁻² du`.

Reuses `NT.thetaClass`, `NT.theta_interval_asymp` (PNT in progressions), `Zeta5.Content.CellCont`,
`one_cell_prime_sum`, `OAI.continuous_darboux`.  Nothing existing is edited.
-/

set_option linter.deprecated false

open Filter Set MeasureTheory
open scoped Topology

namespace CatalanCore.Uniform.Content.Generic

open CatalanCore.NT CatalanCore.Zeta5.Content CatalanCore.Zeta5.Sum OAI.Zeta5.Workers.W14

/-! ### Class Riemann sums -/

/-- The primes `p ≡ r (q)` with `α R < p ≤ β R` (as a window of naturals). -/
noncomputable def cwin (q : ℕ) (r : ZMod q) (α β R : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊α * R⌋₊ ⌊β * R⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r)

/-- `R⁻¹ Σ_{α R < p ≤ β R, p ≡ r (q)} F(p/R) log p`. -/
noncomputable def cwsum (q : ℕ) (r : ZMod q) (F : ℝ → ℝ) (α β R : ℝ) : ℝ :=
  (∑ p ∈ cwin q r α β R, F ((p : ℝ) / R) * Real.log (p : ℝ)) / R

/-- The normalised class `θ`-increment. -/
noncomputable def thetaGap (q : ℕ) (r : ZMod q) (α β R : ℝ) : ℝ :=
  (thetaClass q r (β * R) - thetaClass q r (α * R)) / R

lemma mem_cwin {q : ℕ} {r : ZMod q} {α β R : ℝ} (hα : 0 ≤ α) (hR : 0 < R) (hαβ : α ≤ β) {p : ℕ}
    (h : p ∈ cwin q r α β R) :
    α < (p : ℝ) / R ∧ (p : ℝ) / R ≤ β ∧ p.Prime ∧ (p : ZMod q) = r := by
  unfold cwin at h
  rw [Finset.mem_filter, Finset.mem_Ioc] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hαR : 0 ≤ α * R := mul_nonneg hα hR.le
  have hβR : 0 ≤ β * R := mul_nonneg (hα.trans hαβ) hR.le
  have h1' := (Nat.floor_lt hαR).mp h1
  have h2' := (Nat.le_floor_iff hβR).mp h2
  exact ⟨(lt_div_iff₀ hR).mpr h1', (div_le_iff₀ hR).mpr h2', h3, h4⟩

lemma cwsum_add_adjacent (q : ℕ) (r : ZMod q) (F : ℝ → ℝ) {α β γ R : ℝ}
    (hαβ : α ≤ β) (hβγ : β ≤ γ) (hR : 0 ≤ R) :
    cwsum q r F α β R + cwsum q r F β γ R = cwsum q r F α γ R := by
  unfold cwsum cwin
  simp only [Finset.sum_filter]
  rw [← add_div]
  congr 1
  exact Finset.sum_Ioc_consecutive
    (fun p : ℕ => if p.Prime ∧ (p : ZMod q) = r then F ((p : ℝ) / R) * Real.log (p : ℝ) else 0)
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hαβ hR))
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hβγ hR))

lemma cwsum_partition (q : ℕ) (r : ZMod q) (F : ℝ → ℝ) (a : ℕ → ℝ) (ha : Monotone a) (n : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∑ i ∈ Finset.range n, cwsum q r F (a i) (a (i + 1)) R = cwsum q r F (a 0) (a n) R := by
  induction n with
  | zero => simp [cwsum, cwin]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    exact cwsum_add_adjacent q r F (ha (Nat.zero_le n)) (ha (Nat.le_succ n)) hR

lemma cwsum_bounds (q : ℕ) (r : ZMod q) {F : ℝ → ℝ} {α β R l u : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hR : 0 < R) (hF : ∀ x ∈ Ioc α β, l ≤ F x ∧ F x ≤ u) :
    l * thetaGap q r α β R ≤ cwsum q r F α β R ∧ cwsum q r F α β R ≤ u * thetaGap q r α β R := by
  have hθ : thetaClass q r (β * R) - thetaClass q r (α * R) =
      ∑ p ∈ cwin q r α β R, Real.log (p : ℝ) := by
    unfold thetaClass cwin
    exact thetaClassN_sub q r (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hαβ hR.le))
  have hlog : ∀ p ∈ cwin q r α β R, 0 ≤ Real.log (p : ℝ) := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (mem_cwin hα hR hαβ hp).2.2.1.one_lt.le)
  unfold thetaGap
  rw [hθ]
  constructor
  · unfold cwsum
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hR.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hm := mem_cwin hα hR hαβ hp
    exact mul_le_mul_of_nonneg_right (hF _ ⟨hm.1, hm.2.1⟩).1 (hlog p hp)
  · unfold cwsum
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hR.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hm := mem_cwin hα hR hαβ hp
    exact mul_le_mul_of_nonneg_right (hF _ ⟨hm.1, hm.2.1⟩).2 (hlog p hp)

lemma cwsum_partition_bounds (q : ℕ) (r : ZMod q) {F : ℝ → ℝ} {n : ℕ} {a l u : ℕ → ℝ} {R : ℝ}
    (ha : Monotone a) (ha0 : 0 ≤ a 0) (hR : 0 < R)
    (hcell : ∀ i < n, ∀ x ∈ Ioc (a i) (a (i + 1)), l i ≤ F x ∧ F x ≤ u i) :
    ∑ i ∈ Finset.range n, l i * thetaGap q r (a i) (a (i + 1)) R ≤ cwsum q r F (a 0) (a n) R ∧
      cwsum q r F (a 0) (a n) R ≤ ∑ i ∈ Finset.range n, u i * thetaGap q r (a i) (a (i + 1)) R := by
  rw [← cwsum_partition q r F a ha n hR.le]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    exact (cwsum_bounds q r (ha0.trans (ha (Nat.zero_le i))) (ha (Nat.le_succ i)) hR
      (hcell i (Finset.mem_range.mp hi))).1
  · refine Finset.sum_le_sum fun i hi => ?_
    exact (cwsum_bounds q r (ha0.trans (ha (Nat.zero_le i))) (ha (Nat.le_succ i)) hR
      (hcell i (Finset.mem_range.mp hi))).2

lemma tendsto_thetaGap (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {α β : ℝ} (hα : 0 < α)
    (hαβ : α ≤ β) :
    Tendsto (fun R : ℝ => thetaGap q r α β R) atTop (𝓝 ((q.totient : ℝ)⁻¹ * (β - α))) := by
  have h := theta_interval_asymp hr hα hαβ
  have e : (β - α) / (q.totient : ℝ) = (q.totient : ℝ)⁻¹ * (β - α) := by ring
  rw [e] at h
  exact h

/-- Riemann squeeze for the class sum, from Darboux envelopes. -/
theorem cwsum_tendsto_of_darboux (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {F : ℝ → ℝ}
    {α β : ℝ} (hα : 0 < α) (_hαβ : α < β)
    (hD : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (a l u : ℕ → ℝ),
      Monotone a ∧ a 0 = α ∧ a n = β ∧ (∀ i < n, a i < a (i + 1)) ∧
      (∀ i < n, ∀ x ∈ Ioc (a i) (a (i + 1)), l i ≤ F x ∧ F x ≤ u i) ∧
      (∫ x in α..β, F x) - ε < ∑ i ∈ Finset.range n, l i * (a (i + 1) - a i) ∧
      (∑ i ∈ Finset.range n, u i * (a (i + 1) - a i)) < (∫ x in α..β, F x) + ε) :
    Tendsto (cwsum q r F α β) atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in α..β, F x)) := by
  have hc : (0 : ℝ) < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  set c : ℝ := (q.totient : ℝ)⁻¹ with hcdef
  have hlim : ∀ (a g : ℕ → ℝ) (n : ℕ), Monotone a → 0 < a 0 →
      Tendsto (fun R : ℝ => ∑ i ∈ Finset.range n, g i * thetaGap q r (a i) (a (i + 1)) R) atTop
        (𝓝 (c * ∑ i ∈ Finset.range n, g i * (a (i + 1) - a i))) := by
    intro a g n ha ha0
    have h := tendsto_finsetSum (Finset.range n) (fun i _ =>
      (tendsto_thetaGap q hr (ha0.trans_le (ha (Nat.zero_le i))) (ha (Nat.le_succ i))).const_mul
        (g i))
    have e : ∑ i ∈ Finset.range n, g i * (c * (a (i + 1) - a i)) =
        c * ∑ i ∈ Finset.range n, g i * (a (i + 1) - a i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h
    exact h
  apply tendsto_order.mpr
  constructor
  · intro v hv
    obtain ⟨n, a, l, u, ha, ha0, han, hs, hb, hl, hu⟩ :=
      hD ((c * (∫ x in α..β, F x) - v) / (2 * c)) (by
        have : 0 < c * (∫ x in α..β, F x) - v := by linarith
        positivity)
    have hp : 0 < a 0 := ha0.symm ▸ hα
    have hcε : c * ((c * (∫ x in α..β, F x) - v) / (2 * c)) = (c * (∫ x in α..β, F x) - v) / 2 := by
      field_simp
    have hm := mul_lt_mul_of_pos_left hl hc
    rw [mul_sub, hcε] at hm
    have hv' : v < c * ∑ i ∈ Finset.range n, l i * (a (i + 1) - a i) := by linarith
    filter_upwards [(tendsto_order.mp (hlim a l n ha hp)).1 v hv',
      eventually_gt_atTop (0 : ℝ)] with R hr1 hR
    have hbound := (cwsum_partition_bounds q r ha hp.le hR hb).1
    rw [ha0, han] at hbound
    exact hr1.trans_le hbound
  · intro v hv
    obtain ⟨n, a, l, u, ha, ha0, han, hs, hb, hl, hu⟩ :=
      hD ((v - c * (∫ x in α..β, F x)) / (2 * c)) (by
        have : 0 < v - c * (∫ x in α..β, F x) := by linarith
        positivity)
    have hp : 0 < a 0 := ha0.symm ▸ hα
    have hcε : c * ((v - c * (∫ x in α..β, F x)) / (2 * c)) = (v - c * (∫ x in α..β, F x)) / 2 := by
      field_simp
    have hm := mul_lt_mul_of_pos_left hu hc
    rw [mul_add, hcε] at hm
    have hv' : c * ∑ i ∈ Finset.range n, u i * (a (i + 1) - a i) < v := by linarith
    filter_upwards [(tendsto_order.mp (hlim a u n ha hp)).2 v hv',
      eventually_gt_atTop (0 : ℝ)] with R hr1 hR
    have hbound := (cwsum_partition_bounds q r ha hp.le hR hb).2
    rw [ha0, han] at hbound
    exact hbound.trans_lt hr1

/-- Two integrands that differ only at the right endpoint change the class sum by at most one term. -/
lemma cwsum_point (q : ℕ) (r : ZMod q) {F F' : ℝ → ℝ} {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hR : 0 < R) (hbR : 1 ≤ b * R) (hFF : ∀ x ∈ Ioo a b, F x = F' x) :
    |cwsum q r F a b R - cwsum q r F' a b R| ≤ |F b - F' b| * (Real.log (b * R) / R) := by
  unfold cwsum
  rw [← sub_div, abs_div, abs_of_pos hR, ← Finset.sum_sub_distrib, div_le_iff₀ hR]
  set S := cwin q r a b R with hS
  have hmem : ∀ p ∈ S, a < (p : ℝ) / R ∧ (p : ℝ) / R ≤ b := fun p hp =>
    ⟨(mem_cwin ha hR hab hp).1, (mem_cwin ha hR hab hp).2.1⟩
  set d : ℕ → ℝ := fun p =>
    F ((p : ℝ) / R) * Real.log (p : ℝ) - F' ((p : ℝ) / R) * Real.log (p : ℝ) with hd
  set M : ℝ := |F b - F' b| * Real.log (b * R) with hM
  have hM0 : 0 ≤ M := mul_nonneg (abs_nonneg _) (Real.log_nonneg hbR)
  have hz : ∀ p ∈ S, d p ≠ 0 → (p : ℝ) / R = b := by
    intro p hp hne
    by_contra hpb
    apply hne
    have hm := hmem p hp
    have hlt : (p : ℝ) / R < b := lt_of_le_of_ne hm.2 hpb
    have := hFF _ ⟨hm.1, hlt⟩
    simp only [hd, this]; ring
  rw [← Finset.sum_filter_of_ne hz]
  set S' := S.filter (fun p : ℕ => (p : ℝ) / R = b) with hS'
  have hbd : ∀ p ∈ S', |d p| ≤ M := by
    intro p hp
    rw [hS', Finset.mem_filter] at hp
    have hpb : (p : ℝ) / R = b := hp.2
    have hpR : (p : ℝ) = b * R := by field_simp at hpb ⊢; linarith
    have : d p = (F b - F' b) * Real.log (p : ℝ) := by
      simp only [hd, hpb]; ring
    rw [this, abs_mul, hM, hpR, abs_of_nonneg (Real.log_nonneg hbR)]
  have hcard : S'.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q' hq
    rw [hS', Finset.mem_filter] at hp hq
    have e1 : (p : ℝ) = q' := by
      have := hp.2.trans hq.2.symm
      field_simp at this; exact this
    exact_mod_cast e1
  calc |∑ p ∈ S', d p| ≤ ∑ p ∈ S', |d p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ S'.card • M := Finset.sum_le_card_nsmul _ _ _ hbd
    _ ≤ M := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h
        · rw [h]; simp [hM0]
        · rw [h]; simp
    _ = |F b - F' b| * (Real.log (b * R) / R) * R := by rw [hM]; field_simp

/-- One continuous cell, class sum (the value of `F` at the right endpoint is arbitrary). -/
theorem cell_tendsto_class (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {F G : ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hG : ContinuousOn G (Icc a b))
    (hFG : ∀ x ∈ Ioo a b, F x = G x) :
    Tendsto (cwsum q r F a b) atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in a..b, F x)) := by
  set F' : ℝ → ℝ := fun x => if x = b then G b else F x with hF'
  have hF'G : ∀ x ∈ Ioc a b, F' x = G x := by
    intro x hx
    by_cases h : x = b
    · simp [hF', h]
    · simp only [hF', if_neg h]; exact hFG x ⟨hx.1, lt_of_le_of_ne hx.2 h⟩
  have heq : Set.EqOn F' F (Set.uIoo a b) := by
    intro x hx
    rw [Set.uIoo_of_le hab.le] at hx
    simp only [hF', if_neg (ne_of_lt hx.2)]
  have hint : (∫ x in a..b, F' x) = ∫ x in a..b, F x := intervalIntegral.integral_congr_uIoo heq
  have hintG : (∫ x in a..b, F' x) = ∫ x in a..b, G x := by
    refine intervalIntegral.integral_congr_uIoo ?_
    intro x hx
    rw [Set.uIoo_of_le hab.le] at hx
    exact hF'G x ⟨hx.1, hx.2.le⟩
  have h1 : Tendsto (cwsum q r F' a b) atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in a..b, F' x)) := by
    refine cwsum_tendsto_of_darboux q hr ha hab (fun ε hε => ?_)
    obtain ⟨n, p, l, u, h1, h2, h3, h4, h5, h6, h7⟩ := continuous_darboux hab hG ε hε
    refine ⟨n, p, l, u, h1, h2, h3, h4, fun i hi x hx => ?_, ?_, ?_⟩
    · have hx' : x ∈ Ioc a b := by
        have e1 := h1 (Nat.zero_le i)
        have e2 := h1 (show i + 1 ≤ n by omega)
        rw [h2] at e1
        rw [h3] at e2
        exact ⟨lt_of_le_of_lt e1 hx.1, hx.2.trans e2⟩
      rw [hF'G x hx']
      exact h5 i hi x hx
    · rw [hintG]; exact h6
    · rw [hintG]; exact h7
  have hb : 0 < b := ha.trans hab
  have herr : Tendsto (fun R : ℝ => cwsum q r F a b R - cwsum q r F' a b R) atTop (𝓝 0) := by
    have hbd : Tendsto (fun R : ℝ => |F b - F' b| * (Real.log (b * R) / R)) atTop (𝓝 0) := by
      simpa using (tendsto_log_mul_div hb).const_mul |F b - F' b|
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_gt_atTop (1 / b)] with R hR
    have hR0 : 0 < R := lt_trans (by positivity) hR
    have hbR : 1 ≤ b * R := by
      have := (div_lt_iff₀ hb).1 hR
      linarith
    rw [Real.norm_eq_abs]
    exact cwsum_point q r ha.le hab.le hR0 hbR (fun x hx => by
      simp only [hF', if_neg (ne_of_lt hx.2)])
  rw [hint] at h1
  have := h1.add herr
  simp only [add_zero] at this
  refine this.congr (fun R => ?_)
  ring

/-! ### The prime sum `psumC` and the finite window -/

/-- `R⁻² Σ_{R/b < p ≤ R/a, p ≡ r (q)} p H(R/p) log p`. -/
noncomputable def psumC (q : ℕ) (r : ZMod q) (H : ℝ → ℝ) (a b R : ℝ) : ℝ :=
  (∑ p ∈ (Finset.Ioc ⌊R / b⌋₊ ⌊R / a⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r),
    (p : ℝ) * H (R / p) * Real.log p) / R ^ 2

lemma psumC_split (q : ℕ) (r : ZMod q) (H : ℝ → ℝ) {a s b R : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hsb : s ≤ b) (hR : 0 ≤ R) :
    psumC q r H a b R = psumC q r H a s R + psumC q r H s b R := by
  unfold psumC
  rw [← add_div]
  congr 1
  have hs : 0 < s := lt_of_lt_of_le ha has
  have h1 : ⌊R / b⌋₊ ≤ ⌊R / s⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_left hR hs hsb)
  have h2 : ⌊R / s⌋₊ ≤ ⌊R / a⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_left hR ha has)
  simp only [Finset.sum_filter]
  rw [← Finset.sum_Ioc_consecutive _ h1 h2, add_comm]

lemma psumC_self (q : ℕ) (r : ZMod q) (H : ℝ → ℝ) (a : ℝ) : psumC q r H a a = fun _ => 0 := by
  funext R; simp [psumC]

lemma psumC_eq_cwsum (q : ℕ) (r : ZMod q) (H : ℝ → ℝ) {a b R : ℝ} (hR : 0 < R) :
    cwsum q r (fun θ => θ * H (1 / θ)) (1 / b) (1 / a) R = psumC q r H a b R := by
  unfold cwsum cwin psumC
  have e1 : (1 / b) * R = R / b := by ring
  have e2 : (1 / a) * R = R / a := by ring
  rw [e1, e2, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  have : 1 / ((p : ℝ) / R) = R / p := one_div_div _ _
  simp only [this]
  field_simp

/-- One cell of the class prime sum. -/
lemma one_cell_prime_sum_class (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {H G : ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hG : ContinuousOn G (Icc a b))
    (hHG : ∀ x ∈ Ioo a b, H x = G x) :
    IntervalIntegrable (fun x => H x / x ^ 3) volume a b ∧
      Tendsto (psumC q r H a b) atTop
        (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in a..b, H x / x ^ 3)) := by
  have hb : 0 < b := ha.trans hab
  refine ⟨(one_cell_prime_sum ha hab hG hHG).1, ?_⟩
  have hcont : ContinuousOn (fun θ : ℝ => θ * G (1 / θ)) (Icc (1 / b) (1 / a)) := by
    apply ContinuousOn.mul continuousOn_id
    refine hG.comp (f := fun θ : ℝ => 1 / θ) ?_ ?_
    · apply ContinuousOn.div continuousOn_const continuousOn_id
      intro θ hθ
      have : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
      exact this.ne'
    · intro θ hθ
      have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
      constructor
      · rw [le_div_iff₀ hθ0]
        have := hθ.2
        rw [le_div_iff₀ ha] at this
        linarith
      · rw [div_le_iff₀ hθ0]
        have := hθ.1
        rw [div_le_iff₀ hb] at this
        linarith
  have hlt : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  have hFG : ∀ θ ∈ Ioo (1 / b) (1 / a), (fun θ : ℝ => θ * H (1 / θ)) θ =
      (fun θ : ℝ => θ * G (1 / θ)) θ := by
    intro θ hθ
    have hθ0 : 0 < θ := lt_trans (by positivity) hθ.1
    have hx : 1 / θ ∈ Ioo a b := by
      constructor
      · rw [lt_div_iff₀ hθ0]
        have := hθ.2
        rw [lt_div_iff₀ ha] at this
        linarith
      · rw [div_lt_iff₀ hθ0]
        have := hθ.1
        rw [div_lt_iff₀ hb] at this
        linarith
    simp only [hHG _ hx]
  have hT := cell_tendsto_class q hr (by positivity : 0 < 1 / b) hlt hcont hFG
  have hint : (∫ θ in (1 / b)..(1 / a), θ * H (1 / θ)) = ∫ x in a..b, H x / x ^ 3 := by
    rw [← integral_inv_comp (fun θ => θ * H (1 / θ)) ha hab.le]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    simp only [one_div, inv_inv]
    field_simp
  rw [hint] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact psumC_eq_cwsum q r H hR

/-- **C03, cells.** `H` continuous off the finite set `S` on `[a, b]`. -/
theorem cell_prime_sum_class (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {H : ℝ → ℝ}
    (S : Finset ℝ) :
    ∀ (N : ℕ) (a b : ℝ), (S.filter (fun s => a < s ∧ s < b)).card ≤ N → 0 < a → a ≤ b →
      CellCont H S a b →
      IntervalIntegrable (fun x => H x / x ^ 3) volume a b ∧
        Tendsto (psumC q r H a b) atTop
          (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in a..b, H x / x ^ 3)) := by
  intro N
  induction N with
  | zero =>
    intro a b hN ha hab hH
    rcases hab.eq_or_lt with heq | hlt
    · subst heq
      refine ⟨IntervalIntegrable.refl, ?_⟩
      simp only [intervalIntegral.integral_same, mul_zero]
      rw [psumC_self]; exact tendsto_const_nhds
    · have hS : ∀ s ∈ S, s ∉ Ioo a b := by
        intro s hs hs'
        have : s ∈ S.filter (fun s => a < s ∧ s < b) := Finset.mem_filter.mpr ⟨hs, hs'⟩
        have := Finset.card_pos.mpr ⟨s, this⟩
        omega
      obtain ⟨G, hG, hHG⟩ := hH a b le_rfl hlt le_rfl hS
      exact one_cell_prime_sum_class q hr ha hlt hG hHG
  | succ N ih =>
    intro a b hN ha hab hH
    by_cases hex : ∃ s ∈ S, a < s ∧ s < b
    · obtain ⟨s, hsS, has, hsb⟩ := hex
      have hsf : s ∈ S.filter (fun s => a < s ∧ s < b) := Finset.mem_filter.mpr ⟨hsS, has, hsb⟩
      have hc1 : (S.filter (fun t => a < t ∧ t < s)).card ≤ N := by
        have hss : S.filter (fun t => a < t ∧ t < s) ⊂ S.filter (fun t => a < t ∧ t < b) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro t ht
            rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, ht.2.1, ht.2.2.trans hsb⟩
          · intro heq
            rw [← heq, Finset.mem_filter] at hsf
            exact lt_irrefl s hsf.2.2
        have := Finset.card_lt_card hss
        omega
      have hc2 : (S.filter (fun t => s < t ∧ t < b)).card ≤ N := by
        have hss : S.filter (fun t => s < t ∧ t < b) ⊂ S.filter (fun t => a < t ∧ t < b) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro t ht
            rw [Finset.mem_filter] at ht ⊢
            exact ⟨ht.1, has.trans ht.2.1, ht.2.2⟩
          · intro heq
            rw [← heq, Finset.mem_filter] at hsf
            exact lt_irrefl s hsf.2.1
        have := Finset.card_lt_card hss
        omega
      obtain ⟨I1, T1⟩ := ih a s hc1 ha has.le (hH.mono le_rfl hsb.le)
      obtain ⟨I2, T2⟩ := ih s b hc2 (ha.trans has) hsb.le (hH.mono has.le le_rfl)
      refine ⟨I1.trans I2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals I1 I2, mul_add]
      refine (T1.add T2).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (psumC_split q r H ha has.le hsb.le hR).symm
    · push Not at hex
      rcases hab.eq_or_lt with heq | hlt
      · subst heq
        refine ⟨IntervalIntegrable.refl, ?_⟩
        simp only [intervalIntegral.integral_same, mul_zero]
        rw [psumC_self]; exact tendsto_const_nhds
      · have hS : ∀ s ∈ S, s ∉ Ioo a b := fun s hs hs' =>
          absurd (hex s hs hs'.1) (not_le.mpr hs'.2)
        obtain ⟨G, hG, hHG⟩ := hH a b le_rfl hlt le_rfl hS
        exact one_cell_prime_sum_class q hr ha hlt hG hHG

/-- **C03 (finite window), real form.** -/
theorem prime_sum_to_integral_real (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {H : ℝ → ℝ}
    (S : Finset ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hH : CellCont H S a b) :
    IntervalIntegrable (fun x => H x / x ^ 3) volume a b ∧
      Tendsto (psumC q r H a b) atTop
        (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in a..b, H x / x ^ 3)) :=
  cell_prime_sum_class q hr S S.card a b (le_trans (Finset.card_filter_le _ _) le_rfl) ha hab hH

/-- **C03: `prime_sum_to_integral`** (finite window, `n : ℕ`, unit class `r` mod `q`).
`n⁻² Σ_{n/b < p ≤ n/a, p ≡ r (q)} p H(n/p) log p → (1/φ(q)) ∫_a^b H(x) x⁻³ dx`. -/
theorem prime_sum_to_integral (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {H : ℝ → ℝ}
    (S : Finset ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hH : CellCont H S a b) :
    IntervalIntegrable (fun x => H x / x ^ 3) volume a b ∧
      Tendsto (fun n : ℕ => psumC q r H a b (n : ℝ)) atTop
        (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in a..b, H x / x ^ 3)) :=
  ⟨(prime_sum_to_integral_real q hr S ha hab hH).1,
    (prime_sum_to_integral_real q hr S ha hab hH).2.comp tendsto_natCast_atTop_atTop⟩

/-! ### The tail form -/

/-- `n⁻² Σ_{p ≤ n/a, p ≡ r (q)} p H(n/p) log p`. -/
noncomputable def psumH (q : ℕ) (r : ZMod q) (H : ℝ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r),
    (p : ℝ) * H ((n : ℝ) / p) * Real.log p) / (n : ℝ) ^ 2

/-- The same with a general weight `w n p`. -/
noncomputable def psumTail (q : ℕ) (r : ZMod q) (w : ℕ → ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r),
    w n p * Real.log p) / (n : ℝ) ^ 2

lemma psumH_split (q : ℕ) (r : ZMod q) (H : ℝ → ℝ) {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (n : ℕ) :
    psumH q r H a n =
      (∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / B⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r),
        (p : ℝ) * H ((n : ℝ) / p) * Real.log p) / (n : ℝ) ^ 2 + psumC q r H a B (n : ℝ) := by
  unfold psumH psumC
  rw [← add_div]
  congr 1
  have hle : ⌊(n : ℝ) / B⌋₊ ≤ ⌊(n : ℝ) / a⌋₊ :=
    Nat.floor_le_floor (div_le_div_of_nonneg_left (Nat.cast_nonneg n) ha haB)
  simp only [Finset.sum_filter]
  exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle).symm

lemma rem_bound (q : ℕ) (r : ZMod q) {H : ℝ → ℝ} {a B C₀ : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hbd : ∀ x, a ≤ x → |H x| ≤ C₀ * x) (n : ℕ) (hn : 1 ≤ n) :
    |(∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / B⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r),
        (p : ℝ) * H ((n : ℝ) / p) * Real.log p) / (n : ℝ) ^ 2| ≤ C₀ * Real.log 4 / B := by
  have hB : 0 < B := ha.trans_le haB
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmB : ((⌊(n : ℝ) / B⌋₊ : ℕ) : ℝ) ≤ n / B := Nat.floor_le (by positivity)
  have hC : 0 ≤ C₀ := by
    have := hbd a le_rfl
    nlinarith [abs_nonneg (H a)]
  have h1 : ∀ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / B⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r),
      |(p : ℝ) * H ((n : ℝ) / p) * Real.log p| ≤ C₀ * n * Real.log p := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp0, hpm⟩, hpp, _⟩ := hp
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    have hpm' : (p : ℝ) ≤ ((⌊(n : ℝ) / B⌋₊ : ℕ) : ℝ) := by exact_mod_cast hpm
    have hpa : (p : ℝ) ≤ n / a :=
      hpm'.trans (hmB.trans (div_le_div_of_nonneg_left hn0.le ha haB))
    have hx : a ≤ (n : ℝ) / p := by
      rw [le_div_iff₀ hp0']
      have := (le_div_iff₀ ha).mp hpa
      linarith
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    rw [abs_mul, abs_mul, abs_of_pos hp0', abs_of_nonneg hlog]
    have := hbd _ hx
    calc (p : ℝ) * |H ((n : ℝ) / p)| * Real.log p
        ≤ (p : ℝ) * (C₀ * ((n : ℝ) / p)) * Real.log p := by gcongr
      _ = C₀ * n * Real.log p := by field_simp
  have hsum : ∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / B⌋₊).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r), Real.log (p : ℝ) ≤
        Chebyshev.theta ((n : ℝ) / B) := by
    unfold Chebyshev.theta
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have hθ := theta_le_linear (y := (n : ℝ) / B) (by positivity)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  calc |∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / B⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r),
        (p : ℝ) * H ((n : ℝ) / p) * Real.log p| / (n : ℝ) ^ 2
      ≤ (∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / B⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r), C₀ * n * Real.log p) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum h1)) (by positivity)
    _ ≤ (C₀ * n * (Real.log 4 * ((n : ℝ) / B))) / (n : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum.trans hθ) (by positivity)
    _ = C₀ * Real.log 4 / B := by field_simp

theorem integrableOn_tail (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {H : ℝ → ℝ}
    {a C₀ : ℝ} (ha : 0 < a) (hcell : ∀ B, a ≤ B → ∃ S : Finset ℝ, CellCont H S a B)
    (hbd : ∀ x, a ≤ x → |H x| ≤ C₀ * x) :
    IntegrableOn (fun x => H x / x ^ 3) (Ioi a) := by
  have hC : 0 ≤ C₀ := by
    have := hbd a le_rfl
    nlinarith [abs_nonneg (H a)]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (C₀ / a) a (l := atTop)
    (b := fun i : ℕ => a + i) ?_ ?_ ?_
  · intro i
    have hai : a ≤ a + i := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    obtain ⟨S, hS⟩ := hcell (a + i) hai
    have := (prime_sum_to_integral_real q hr S ha hai hS).1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hai).mp this
  · exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  · filter_upwards with i
    have hai : a ≤ a + i := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    obtain ⟨S, hS⟩ := hcell (a + i) hai
    have hII := (prime_sum_to_integral_real q hr S ha hai hS).1
    have h0 : (0 : ℝ) ∉ Set.uIcc a (a + i) := by
      rw [Set.uIcc_of_le hai]; intro h; linarith [h.1]
    have hg : IntervalIntegrable (fun x : ℝ => C₀ * x ^ (-2 : ℤ)) volume a (a + i) :=
      (intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).const_mul C₀
    have hmono : ∫ x in a..a + i, ‖H x / x ^ 3‖ ≤ ∫ x in a..a + i, C₀ * x ^ (-2 : ℤ) := by
      apply intervalIntegral.integral_mono_on hai hII.norm hg
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < x ^ 3),
        div_le_iff₀ (by positivity)]
      have e : x ^ (-2 : ℤ) * x ^ 3 = x := by
        rw [zpow_neg, zpow_ofNat]; field_simp
      calc |H x| ≤ C₀ * x := hbd x hx.1
        _ = C₀ * x ^ (-2 : ℤ) * x ^ 3 := by rw [mul_assoc, e]
    have hcalc : ∫ x in a..a + i, C₀ * x ^ (-2 : ℤ) = C₀ * ((a + i) ^ (-1 : ℤ) - a ^ (-1 : ℤ)) /
        (-1) := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
      norm_num
      ring
    have hpos : 0 ≤ (a + i) ^ (-1 : ℤ) := by
      have : 0 < a + i := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
      positivity
    have : C₀ * ((a + i) ^ (-1 : ℤ) - a ^ (-1 : ℤ)) / (-1) ≤ C₀ / a := by
      simp only [zpow_neg_one]
      have : 0 ≤ C₀ * (a + i)⁻¹ := mul_nonneg hC (by simpa using hpos)
      have e : C₀ * ((a + i)⁻¹ - a⁻¹) / (-1) = C₀ * a⁻¹ - C₀ * (a + i)⁻¹ := by ring
      rw [e, div_eq_mul_inv]
      linarith
    linarith

theorem psumH_tendsto (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {H : ℝ → ℝ} {a C₀ : ℝ}
    (ha : 0 < a) (hcell : ∀ B, a ≤ B → ∃ S : Finset ℝ, CellCont H S a B)
    (hbd : ∀ x, a ≤ x → |H x| ≤ C₀ * x) :
    Tendsto (psumH q r H a) atTop
      (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in Ioi a, H x / x ^ 3)) := by
  have hint := integrableOn_tail q hr ha hcell hbd
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hI : Tendsto (fun B : ℝ => (q.totient : ℝ)⁻¹ * ∫ x in a..B, H x / x ^ 3) atTop
      (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in Ioi a, H x / x ^ 3)) :=
    (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).const_mul _
  have hε3 : 0 < ε / 3 := by positivity
  have e2 : ∀ᶠ B : ℝ in atTop, C₀ * Real.log 4 / B < ε / 3 :=
    ((tendsto_const_nhds (x := C₀ * Real.log 4)).div_atTop tendsto_id).eventually
      (gt_mem_nhds hε3)
  have e3 := hI.eventually (Metric.ball_mem_nhds _ hε3)
  obtain ⟨B, hB1, hB2, hB3⟩ := ((eventually_ge_atTop a).and (e2.and e3)).exists
  obtain ⟨S, hS⟩ := hcell B hB1
  have hfin := (prime_sum_to_integral q hr S ha hB1 hS).2
  filter_upwards [Metric.tendsto_nhds.mp hfin (ε / 3) hε3, eventually_ge_atTop 1] with n h1 hn
  rw [psumH_split q r H ha hB1 n]
  have h2 := rem_bound q r ha hB1 hbd n hn
  rw [Real.dist_eq] at h1 ⊢
  have h3 := Metric.mem_ball.mp hB3
  rw [Real.dist_eq] at h3
  have h4 := abs_lt.mp h1
  have h5 := abs_lt.mp h3
  have h6 := abs_le.mp h2
  rw [abs_lt]
  constructor <;> linarith [h6.1, h6.2]

lemma psumTail_diff (q : ℕ) (r : ZMod q) {H : ℝ → ℝ} {a C₀ : ℝ} (w : ℕ → ℕ → ℝ)
    (E : ℕ → Finset ℕ) (M : ℕ → ℝ) (ha : 0 < a) (hbd : ∀ x, a ≤ x → |H x| ≤ C₀ * x)
    (hM : ∀ n, 0 ≤ M n)
    (hw : ∀ n p : ℕ, p.Prime → (p : ZMod q) = r → (p : ℝ) ≤ n / a → p ∉ E n →
      w n p = p * H ((n : ℝ) / p))
    (hwE : ∀ n, ∀ p ∈ E n, |w n p| ≤ n * M n) (n : ℕ) (hn : 1 ≤ n) :
    |psumTail q r w a n - psumH q r H a n| ≤ (M n + C₀) * (∑ p ∈ E n, Real.log (p : ℝ)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hC : 0 ≤ C₀ := by
    have := hbd a le_rfl
    nlinarith [abs_nonneg (H a)]
  unfold psumTail psumH
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
    ← Finset.sum_sub_distrib]
  set W := (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r)
    with hW
  have hterm : ∀ p ∈ W, |w n p * Real.log p - (p : ℝ) * H ((n : ℝ) / p) * Real.log p| ≤
      if p ∈ E n then (n * M n + C₀ * n) * Real.log p else 0 := by
    intro p hp
    rw [hW, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp0, hpf⟩, hpp, hpr⟩ := hp
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    have hpa : (p : ℝ) ≤ n / a := (Nat.le_floor_iff (by positivity)).mp hpf
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    by_cases hE : p ∈ E n
    · rw [if_pos hE]
      have hx : a ≤ (n : ℝ) / p := by
        rw [le_div_iff₀ hp0']
        have := (le_div_iff₀ ha).mp hpa
        linarith
      have h1 : |(p : ℝ) * H ((n : ℝ) / p)| ≤ C₀ * n := by
        rw [abs_mul, abs_of_pos hp0']
        calc (p : ℝ) * |H ((n : ℝ) / p)| ≤ (p : ℝ) * (C₀ * ((n : ℝ) / p)) := by
              gcongr; exact hbd _ hx
          _ = C₀ * n := by field_simp
      have h2 := hwE n p hE
      have e : w n p * Real.log p - (p : ℝ) * H ((n : ℝ) / p) * Real.log p =
          (w n p - (p : ℝ) * H ((n : ℝ) / p)) * Real.log p := by ring
      rw [e, abs_mul, abs_of_nonneg hlog]
      refine mul_le_mul_of_nonneg_right ?_ hlog
      calc |w n p - (p : ℝ) * H ((n : ℝ) / p)| ≤ |w n p| + |(p : ℝ) * H ((n : ℝ) / p)| :=
            abs_sub _ _
        _ ≤ n * M n + C₀ * n := by linarith
    · rw [if_neg hE, hw n p hpp hpr hpa hE]; simp
  calc |∑ p ∈ W, (w n p * Real.log p - (p : ℝ) * H ((n : ℝ) / p) * Real.log p)| / (n : ℝ) ^ 2
      ≤ (∑ p ∈ W, if p ∈ E n then (n * M n + C₀ * n) * Real.log p else 0) / (n : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ((n * M n + C₀ * n) * ∑ p ∈ E n, Real.log (p : ℝ)) / (n : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => ?_)
        · intro p hp; exact (Finset.mem_filter.mp hp).2
        · exact mul_nonneg (by nlinarith [hM n]) (Real.log_natCast_nonneg p)
    _ = (M n + C₀) * (∑ p ∈ E n, Real.log (p : ℝ)) / n := by field_simp

/-- **C03, tail form (`prime_sum_to_integral_tail`).**  `H` is piecewise continuous with finitely
many breaks on each `[a, B]` (infinitely many in all), `|H x| ≤ C₀ x` (the uniform bound
`|φ_p| ≤ C₀`), the weights are `p H(n/p)` off an exceptional set `E n` where only
`|w n p| ≤ n M n` is known, and the exceptional cost `(M n + C₀) Σ_{E n} log p / n → 0`. -/
theorem prime_sum_to_integral_tail (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r)
    {H : ℝ → ℝ} {a C₀ : ℝ} (ha : 0 < a)
    (hcell : ∀ B, a ≤ B → ∃ S : Finset ℝ, CellCont H S a B)
    (hbd : ∀ x, a ≤ x → |H x| ≤ C₀ * x)
    (w : ℕ → ℕ → ℝ) (E : ℕ → Finset ℕ) (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n)
    (hw : ∀ n p : ℕ, p.Prime → (p : ZMod q) = r → (p : ℝ) ≤ n / a → p ∉ E n →
      w n p = p * H ((n : ℝ) / p))
    (hwE : ∀ n, ∀ p ∈ E n, |w n p| ≤ n * M n)
    (hE : Tendsto (fun n : ℕ => (M n + C₀) * (∑ p ∈ E n, Real.log (p : ℝ)) / n) atTop (𝓝 0)) :
    IntegrableOn (fun x => H x / x ^ 3) (Ioi a) ∧
      Tendsto (psumTail q r w a) atTop
        (𝓝 ((q.totient : ℝ)⁻¹ * ∫ x in Ioi a, H x / x ^ 3)) := by
  refine ⟨integrableOn_tail q hr ha hcell hbd, ?_⟩
  have h1 := psumH_tendsto q hr ha hcell hbd
  have hd : Tendsto (fun n : ℕ => psumTail q r w a n - psumH q r H a n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hE
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact psumTail_diff q r w E M ha hbd hM hw hwE n hn
  have := h1.add hd
  simp only [add_zero] at this
  exact this.congr (fun n => by ring)

/-- **Reader form** (IR9 with the audit repair R4): `φ` piecewise continuous with finitely many
breaks on each `[a, B]`, `|φ| ≤ C₀`, `φ_p = φ(n/p)` off the exceptional set `E n`.
`n⁻¹ Σ_{p ≤ n/a, p ≡ r (q)} φ_p log p → (1/φ(q)) ∫_{u > a} φ(u) u⁻² du`. -/
theorem reader_integration (q : ℕ) [NeZero q] {r : ZMod q} (hr : IsUnit r) {φ : ℝ → ℝ}
    {a C₀ : ℝ} (ha : 0 < a) (hcell : ∀ B, a ≤ B → ∃ S : Finset ℝ, CellCont φ S a B)
    (hbd : ∀ x, a ≤ x → |φ x| ≤ C₀)
    (φp : ℕ → ℕ → ℝ) (E : ℕ → Finset ℕ) (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n)
    (hφ : ∀ n p : ℕ, p.Prime → (p : ZMod q) = r → (p : ℝ) ≤ n / a → p ∉ E n →
      φp n p = φ ((n : ℝ) / p))
    (hφE : ∀ n, ∀ p ∈ E n, |φp n p| ≤ M n)
    (hE : Tendsto (fun n : ℕ => (M n + C₀) * (∑ p ∈ E n, Real.log (p : ℝ)) / n) atTop (𝓝 0)) :
    IntegrableOn (fun u => φ u / u ^ 2) (Ioi a) ∧
      Tendsto (fun n : ℕ =>
        (∑ p ∈ (Finset.Ioc 0 ⌊(n : ℝ) / a⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (p : ZMod q) = r), φp n p * Real.log p) / n) atTop
        (𝓝 ((q.totient : ℝ)⁻¹ * ∫ u in Ioi a, φ u / u ^ 2)) := by
  have hcellH : ∀ B, a ≤ B → ∃ S : Finset ℝ, CellCont (fun u => u * φ u) S a B := by
    intro B hB
    obtain ⟨S, hS⟩ := hcell B hB
    refine ⟨S, fun l r' hl hlr hr' hSS => ?_⟩
    obtain ⟨G, hG, hGe⟩ := hS l r' hl hlr hr' hSS
    exact ⟨fun u => u * G u, continuousOn_id.mul hG, fun x hx => by simp only [hGe x hx]⟩
  have hbdH : ∀ x, a ≤ x → |(fun u => u * φ u) x| ≤ C₀ * x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx
    simp only [abs_mul, abs_of_pos hx0]
    have := hbd x hx
    nlinarith
  have hfun : ∀ x ∈ Ioi a, (fun u => u * φ u) x / x ^ 3 = φ x / x ^ 2 := by
    intro x hx
    have hx0 : 0 < x := lt_trans ha hx
    simp only; field_simp
  have hw : ∀ n p : ℕ, p.Prime → (p : ZMod q) = r → (p : ℝ) ≤ n / a → p ∉ E n →
      (n : ℝ) * φp n p = p * ((fun u => u * φ u) ((n : ℝ) / p)) := by
    intro n p hp hpr hpa hpE
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    simp only [hφ n p hp hpr hpa hpE]
    field_simp
  obtain ⟨hI, hT⟩ := prime_sum_to_integral_tail q hr ha hcellH hbdH
    (fun n p => (n : ℝ) * φp n p) E M hM hw (fun n p hp => by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (hφE n p hp) (Nat.cast_nonneg n)) hE
  have hI' : IntegrableOn (fun u => φ u / u ^ 2) (Ioi a) :=
    hI.congr_fun hfun measurableSet_Ioi
  refine ⟨hI', ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hfun] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold psumTail
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  field_simp

end CatalanCore.Uniform.Content.Generic

#print axioms CatalanCore.Uniform.Content.Generic.cell_prime_sum_class
#print axioms CatalanCore.Uniform.Content.Generic.prime_sum_to_integral
#print axioms CatalanCore.Uniform.Content.Generic.prime_sum_to_integral_tail
#print axioms CatalanCore.Uniform.Content.Generic.reader_integration
