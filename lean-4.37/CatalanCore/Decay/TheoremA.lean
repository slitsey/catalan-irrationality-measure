module

public import CatalanCore.Decay.ComplexContour
public import CatalanCore.Zeta5.Energy.Stirling
public import CatalanCore.Decay.WeakAsymp

@[expose] public section

/-!
# The abstract assembly of Theorem A (Lai decay, LD09)

Generic in the weight space `(X, m)`, the weight `w`, the point map `z` and the dual measure `σ`
(`BallMaj`, mass `Cm`).  From the Heine bound (`heine_complex_bound`) and a bound of the weight
integral `∫ ‖w‖ exp(2n · potC σ (z/n)) dm ≤ exp (n ℓ + L log n + c₀)` (Lemma W and `W_σ ≤ ℓ`
supply it), the Hankel determinant of order `M = n · Cm` satisfies

`‖det‖ / ∏_{i<M} (i!)² ≤ exp (n² (κ(Cm) - energyC σ + Cm ℓ) + R n)`,  `κ(Cm) = Cm² (3/2 - log Cm)`,
`R n = Cm (3 + L) n log n + (2 Cm log Cm + Cm c₀) n + 2 Cm A`  (`theoremA_abstract`).

Here `-energyC σ = I(σ)` is the paper's energy, so the exponent is the paper's `-D n²` with
`D = -κ - I(σ) - Cm ℓ`.
-/

open MeasureTheory Set Real Filter Topology Finset CatalanCore.Decay.ComplexEnergy
  CatalanCore.Decay.ComplexContour

namespace CatalanCore.Decay.TheoremA

/-- An antiderivative of `x log x`. -/
noncomputable def Gx (x : ℝ) : ℝ := x ^ 2 / 2 * Real.log x - x ^ 2 / 4

lemma hasDerivAt_Gx {x : ℝ} (hx : 0 < x) : HasDerivAt Gx (x * Real.log x) x := by
  have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x / 2) x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h4 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * x / 4) x := by
    simpa using (hasDerivAt_pow 2 x).div_const 4
  have key : HasDerivAt (fun x : ℝ => x ^ 2 / 2 * Real.log x - x ^ 2 / 4)
      (2 * x / 2 * Real.log x + x ^ 2 / 2 * x⁻¹ - 2 * x / 4) x :=
    (h3.mul (Real.hasDerivAt_log hx.ne')).sub h4
  have hx0 : x ≠ 0 := hx.ne'
  have e : 2 * x / 2 * Real.log x + x ^ 2 / 2 * x⁻¹ - 2 * x / 4 = x * Real.log x := by
    field_simp; ring
  rw [e] at key
  exact key

lemma integral_x_log' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x * Real.log x = Gx b - Gx a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_Gx ?_) ?_
  · rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine continuousOn_id.mul (ContinuousOn.log continuousOn_id ?_)
    intro x hx
    exact (lt_of_lt_of_le ha hx.1).ne'

lemma monotoneOn_x_log' : MonotoneOn (fun x : ℝ => x * Real.log x) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  exact mul_le_mul hxy (Real.log_le_log (by linarith) hxy) hlog (by linarith)

lemma sum_range_cast' (m : ℕ) : ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_{i<M} log i! ≥ ½ M² log M - ¾ M² - M log M` for `M ≥ 2`. -/
theorem sum_log_factorial_ge {M : ℕ} (hM : 2 ≤ M) :
    (M : ℝ) ^ 2 / 2 * Real.log M - 3 / 4 * (M : ℝ) ^ 2 - M * Real.log M ≤
      ∑ i ∈ range M, Real.log (i.factorial) := by
  -- step 1: `log i! ≥ i log i - i`
  have hstep1 : ∑ i ∈ range M, ((i : ℝ) * Real.log i - i) ≤ ∑ i ∈ range M, Real.log (i.factorial) :=
    Finset.sum_le_sum fun i _ => CatalanCore.Zeta5.Energy.log_factorial_ge i
  have hsplit : ∑ i ∈ range M, ((i : ℝ) * Real.log i - i) =
      ∑ i ∈ range M, ((i : ℝ) * Real.log i) - (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    rw [Finset.sum_sub_distrib, sum_range_cast']
  -- step 2: sum versus integral for `i log i` (monotone on `[1, ∞)`)
  have hmono : MonotoneOn (fun x : ℝ => x * Real.log x) (Set.Icc 1 (1 + ((M - 2 : ℕ) : ℝ))) :=
    monotoneOn_x_log'.mono fun x hx => hx.1
  have hcmp := hmono.integral_le_sum
  have hcast : (1 : ℝ) + ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast, integral_x_log' one_pos (by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)] at hcmp
  have hsum : ∑ i ∈ range M, ((i : ℝ) * Real.log i) =
      ∑ i ∈ range (M - 2), (1 + ((i + 1 : ℕ) : ℝ)) * Real.log (1 + ((i + 1 : ℕ) : ℝ)) := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, Real.log_one,
      mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring_nf
  rw [hsum] at hsplit
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hG1 : Gx 1 = -1 / 4 := by unfold Gx; norm_num
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
  have hlogratio : Real.log ((M : ℝ) - 1) ≥ Real.log M - 1 / ((M : ℝ) - 1) := by
    have h1 : Real.log ((M : ℝ) - 1) = Real.log M + Real.log (((M : ℝ) - 1) / M) := by
      rw [← Real.log_mul hMpos.ne' (div_pos hM1 hMpos).ne']
      congr 1; field_simp
    have h2 : Real.log (((M : ℝ) - 1) / M) = - Real.log ((M : ℝ) / (M - 1)) := by
      rw [← Real.log_inv]; congr 1; rw [inv_div]
    have h3 : Real.log ((M : ℝ) / (M - 1)) ≤ (M : ℝ) / (M - 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hMpos hM1)
    have h4 : (M : ℝ) / (M - 1) - 1 = 1 / ((M : ℝ) - 1) := by
      have : (M : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hGM : Gx ((M : ℝ) - 1) ≥ (M : ℝ) ^ 2 / 2 * Real.log M - M * Real.log M -
      ((M : ℝ) - 1) / 2 - ((M : ℝ) - 1) ^ 2 / 4 := by
    unfold Gx
    have hpos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
    have e2 : ((M : ℝ) - 1) ^ 2 * (1 / ((M : ℝ) - 1)) = (M : ℝ) - 1 := by
      field_simp
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hlogratio.le (sq_nonneg ((M : ℝ) - 1))]
  have hf1 : (0 : ℝ) ≤ 1 * Real.log 1 := by simp
  nlinarith [hstep1, hsplit, hcmp, hGM, hG1]

/-- **Theorem A, abstract assembly** (LD09).  See the module docstring. -/
theorem theoremA_abstract {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
    {σ : Measure ℂ} [IsFiniteMeasure σ] {b A α : ℝ} (hσ : BallMajA σ b A α)
    (w z : X → ℂ) {Cm : ℝ} (hCm : σ.real univ = Cm) (hCm0 : 0 < Cm)
    {n : ℕ} (hn : 2 ≤ n) {M : ℕ} (hM : (M : ℝ) = n * Cm) (hM2 : 2 ≤ M)
    (hint : ∀ i j : Fin M, Integrable (fun x => w x * z x ^ (i : ℕ) * z x ^ (j : ℕ)) m)
    (hG : Integrable (fun x => ‖w x‖ * Real.exp (2 * n * potC σ (z x / n))) m)
    {ℓ L c₀ : ℝ}
    (hW : ∫ x, ‖w x‖ * Real.exp (2 * n * potC σ (z x / n)) ∂m ≤
      Real.exp (n * ℓ + L * Real.log n + c₀)) :
    ‖(Matrix.of fun i j : Fin M => ∫ x, w x * z x ^ ((i : ℕ) + (j : ℕ)) ∂m).det‖ /
        ∏ i ∈ range M, ((i.factorial : ℝ)) ^ 2 ≤
      Real.exp ((n : ℝ) ^ 2 * (Cm ^ 2 * (3 / 2 - Real.log Cm) - energyC σ + Cm * ℓ) +
        (Cm * (1 + 2 / α + L) * n * Real.log n + (2 * Cm * Real.log Cm + Cm * c₀) * n + 2 * Cm * A / α)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hMs : (M : ℝ) = n * σ.real univ := by rw [hCm]; exact hM
  have hε : (0 : ℝ) < ((n : ℝ) ^ (2 / α))⁻¹ := by positivity
  have hheine := heine_complex_bound m hσ w z hn0 hMs hε hint hG
  set Gint : ℝ := ∫ x, ‖w x‖ * Real.exp (2 * n * potC σ (z x / n)) ∂m with hGint
  have hG0 : 0 ≤ Gint := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hGM : Gint ^ M ≤ Real.exp (n * ℓ + L * Real.log n + c₀) ^ M := pow_le_pow_left₀ hG0 hW M
  rw [← Real.exp_nat_mul] at hGM
  have hfac : (1 : ℝ) / (M.factorial : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero M)
  -- the product of squared factorials
  have hprod : ∏ i ∈ range M, ((i.factorial : ℝ)) ^ 2 =
      Real.exp (2 * ∑ i ∈ range M, Real.log (i.factorial)) := by
    have hp : ∏ i ∈ range M, (i.factorial : ℝ) = Real.exp (∑ i ∈ range M, Real.log (i.factorial)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (by positivity)).symm
    rw [Finset.prod_pow, hp, ← Real.exp_nat_mul]
    norm_num
  have hlb := sum_log_factorial_ge hM2
  have hbound : ‖(Matrix.of fun i j : Fin M => ∫ x, w x * z x ^ ((i : ℕ) + (j : ℕ)) ∂m).det‖ ≤
      Real.exp (boundConst σ A α n M ((n : ℝ) ^ (2 / α))⁻¹ + M * (n * ℓ + L * Real.log n + c₀)) := by
    refine hheine.trans ?_
    rw [Real.exp_add]
    calc 1 / (M.factorial : ℝ) * (Real.exp (boundConst σ A α n M ((n : ℝ) ^ (2 / α))⁻¹) * Gint ^ M)
        ≤ 1 * (Real.exp (boundConst σ A α n M ((n : ℝ) ^ (2 / α))⁻¹) * Real.exp (M * (n * ℓ + L * Real.log n + c₀))) := by
          refine mul_le_mul hfac (mul_le_mul_of_nonneg_left hGM (Real.exp_pos _).le) ?_ (by norm_num)
          positivity
      _ = _ := by ring
  rw [hprod, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  -- the exponent
  have hlogM : Real.log M = Real.log n + Real.log Cm := by
    rw [hM, Real.log_mul hn0.ne' hCm0.ne']
  have hlogε : Real.log (((n : ℝ) ^ (2 / α))⁻¹) = -(2 / α) * Real.log n := by
    rw [Real.log_inv, Real.log_rpow hn0]; ring
  unfold boundConst
  rw [hlogε]
  have hεα : (((n : ℝ) ^ (2 / α))⁻¹) ^ α = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hn0.le,
      show 2 / α * α = 2 by field_simp [hσ.α_pos.ne']]
    rw [Real.rpow_two]
  have hcancel : 2 * (n : ℝ) * M * (A * (((n : ℝ) ^ (2 / α))⁻¹) ^ α / α) = 2 * Cm * A / α := by
    rw [hεα, hM]; field_simp
  rw [hcancel]
  have hS : 2 * ((M : ℝ) ^ 2 / 2 * Real.log M - 3 / 4 * (M : ℝ) ^ 2 - M * Real.log M) ≤
      2 * ∑ i ∈ range M, Real.log (i.factorial) := by linarith
  have hM' : (M : ℝ) = n * Cm := hM
  have key : (M : ℝ) * ((M : ℝ) - 1) * Real.log n - M * (-(2 / α) * Real.log n) + 2 * Cm * A / α -
      (n : ℝ) ^ 2 * energyC σ + M * (n * ℓ + L * Real.log n + c₀) -
      2 * ((M : ℝ) ^ 2 / 2 * Real.log M - 3 / 4 * (M : ℝ) ^ 2 - M * Real.log M) =
      (n : ℝ) ^ 2 * (Cm ^ 2 * (3 / 2 - Real.log Cm) - energyC σ + Cm * ℓ) +
        (Cm * (1 + 2 / α + L) * n * Real.log n + (2 * Cm * Real.log Cm + Cm * c₀) * n + 2 * Cm * A / α) := by
    rw [hlogM, hM']
    ring
  linarith [key, hS]

/-! ### The `ε`-form -/

/-- Every `c₁ n log n + c₂ n + c₃` is eventually below `ε n²`. -/
lemma eventually_remainder_le (c1 c2 c3 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c1 * n * Real.log n + c2 * n + c3 ≤ ε * (n : ℝ) ^ 2 := by
  have hlog : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hδpos : 0 < ε / (3 * (|c1| + 1)) := by positivity
  have h1 := hlog.def hδpos
  have h2 : ∀ᶠ n : ℕ in atTop, 3 * |c2| / ε ≤ (n : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈3 * |c2| / ε⌉₊] with n hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h3 : ∀ᶠ n : ℕ in atTop, 3 * |c3| / ε ≤ (n : ℝ) ∧ (1 : ℝ) ≤ n := by
    filter_upwards [eventually_ge_atTop ⌈3 * |c3| / ε⌉₊, eventually_ge_atTop 1] with n hn hn1
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hn), by exact_mod_cast hn1⟩
  filter_upwards [h1, h2, h3] with n hn1 hn2 ⟨hn3, hn4⟩
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn4
  rw [Real.norm_of_nonneg hlogn0, Real.norm_of_nonneg hn0] at hn1
  have e1 : c1 * n * Real.log n ≤ ε / 3 * (n : ℝ) ^ 2 := by
    have : c1 * n * Real.log n ≤ |c1| * n * (ε / (3 * (|c1| + 1)) * n) :=
      calc c1 * n * Real.log n ≤ |c1| * n * Real.log n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hn0) hlogn0
        _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (by positivity)
    refine this.trans ?_
    have hr : |c1| * (ε / (3 * (|c1| + 1))) ≤ ε / 3 := by
      have : |c1| * (ε / (3 * (|c1| + 1))) = ε / 3 * (|c1| / (|c1| + 1)) := by
        field_simp
      rw [this]
      have : |c1| / (|c1| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith [hε]
    calc |c1| * n * (ε / (3 * (|c1| + 1)) * n) = (|c1| * (ε / (3 * (|c1| + 1)))) * (n : ℝ) ^ 2 := by ring
      _ ≤ ε / 3 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)
  have e2 : c2 * n ≤ ε / 3 * (n : ℝ) ^ 2 := by
    have : 3 * |c2| ≤ ε * n := by
      rw [div_le_iff₀ hε] at hn2; linarith
    nlinarith [le_abs_self c2, abs_nonneg c2]
  have e3 : c3 ≤ ε / 3 * (n : ℝ) ^ 2 := by
    have : 3 * |c3| ≤ ε * n := by
      rw [div_le_iff₀ hε] at hn3; linarith
    nlinarith [le_abs_self c3, abs_nonneg c3]
  linarith

universe u

/-- **Theorem A, `ε`-form** (LD09, generic): with `D = -(κ(Cm) - energyC σ + Cm ℓ)`, for every `ε > 0`
there is `R₀` (depending only on `Cm, A, ℓ, L, c₀, ε`) such that for all weight spaces, all
`n ≥ R₀` and `M = n Cm` satisfying the hypotheses, `‖det‖ / ∏ (i!)² ≤ exp (-(D - ε) n²)`. -/
theorem theoremA_eventually {σ : Measure ℂ} [IsFiniteMeasure σ] {b A α : ℝ} (hσ : BallMajA σ b A α)
    {Cm : ℝ} (hCm : σ.real univ = Cm) (hCm0 : 0 < Cm) (ℓ L c₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ {X : Type u} [MeasurableSpace X] (m : Measure X) [SigmaFinite m] (w z : X → ℂ)
      {n M : ℕ}, R₀ ≤ n → (M : ℝ) = n * Cm →
      (∀ i j : Fin M, Integrable (fun x => w x * z x ^ (i : ℕ) * z x ^ (j : ℕ)) m) →
      Integrable (fun x => ‖w x‖ * Real.exp (2 * n * potC σ (z x / n))) m →
      (∫ x, ‖w x‖ * Real.exp (2 * n * potC σ (z x / n)) ∂m ≤
        Real.exp (n * ℓ + L * Real.log n + c₀)) →
      ‖(Matrix.of fun i j : Fin M => ∫ x, w x * z x ^ ((i : ℕ) + (j : ℕ)) ∂m).det‖ /
          ∏ i ∈ range M, ((i.factorial : ℝ)) ^ 2 ≤
        Real.exp (-(-(Cm ^ 2 * (3 / 2 - Real.log Cm) - energyC σ + Cm * ℓ) - ε) * (n : ℝ) ^ 2) := by
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (eventually_remainder_le (Cm * (1 + 2 / α + L)) (2 * Cm * Real.log Cm + Cm * c₀) (2 * Cm * A / α) hε)
  refine ⟨max R₁ (max 2 ⌈2 / Cm⌉₊), ?_⟩
  intro X _ m _ w z n M hn hM hint hG hW
  have hn1 : R₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : ⌈2 / Cm⌉₊ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hM2 : 2 ≤ M := by
    have h1 : 2 / Cm ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn3)
    have h2 : (2 : ℝ) ≤ n * Cm := by rwa [div_le_iff₀ hCm0] at h1
    have : (2 : ℝ) ≤ M := by rw [hM]; exact h2
    exact_mod_cast this
  have h := theoremA_abstract m hσ w z hCm hCm0 hn2 hM hM2 hint hG hW
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have := hR₁ n hn1
  nlinarith [this]

/-! ### Theorem A for vector species, multiple planes and atom sets (D01)

The partition function `partitionZ` and the pointwise, volume and atom bounds are in
`Decay/WeakGas`, `Decay/WeakCore`, `Decay/WeakAsymp`; the one-species one-plane statement
`theoremA_abstract` above is the specialisation with a single species, a single plane, unit charge
and no atoms, in the Hankel form. -/

section Weak

open CatalanCore.Decay.WeakGas CatalanCore.Decay.SignedEnergy

variable {κ P J : Type} [Fintype κ] [DecidableEq κ] [Fintype P] [Fintype J]
  {X : κ → Type u} [∀ k, MeasurableSpace (X k)]

/-- The dual value `D(σ, ℓ) = ∑_k T_k ℓ_k - 𝒬(σ) - d(σ, ℓ)`, `d = ∑_k d_k`. -/
noncomputable def dualValue (T ℓ d : κ → ℝ) (Q : ℝ) : ℝ := ∑ k, T k * ℓ k - Q - ∑ k, d k

lemma measurable_siteWt (ρ : P → J → Measure ℂ) [∀ p j, IsFiniteMeasure (ρ p j)]
    (w : P → J → ℝ) (φ : P → ∀ k, X k → ℂ) (hφ : ∀ p k, Measurable (φ p k)) (c : P → κ → ℝ)
    (K γ : ℝ) (k : κ) : Measurable (siteWt ρ w φ c K γ k) := by
  unfold siteWt siteG trialPot
  exact (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_potC (ρ p j)).comp (hφ p k)))))).mul
    (Finset.measurable_prod _ fun p _ => (measurable_const.add (hφ p k).norm).pow_const γ)

lemma measurable_fieldPhi (ρ : P → J → Measure ℂ) [∀ p j, IsFiniteMeasure (ρ p j)]
    (w : P → J → ℝ) (φ : P → ∀ k, X k → ℂ) (hφ : ∀ p k, Measurable (φ p k)) (c : P → κ → ℝ)
    (V : ∀ k, X k → ℝ) (hV : ∀ k, Measurable (V k)) (k : κ) :
    Measurable (fieldPhi V c w ρ φ k) := by
  unfold fieldPhi trialPot
  exact (hV k).sub (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((measurable_potC (ρ p j)).comp (hφ p k)))))

open scoped Classical in
lemma partitionZ_nonneg (m : ∀ k, Measure (X k)) (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ)
    (W Wa : ∀ k, X k → ℝ) (hW : ∀ k x, 0 ≤ W k x) (hWa : ∀ k x, 0 ≤ Wa k x) (N : κ → ℕ)
    (Λ : ∀ k, Finset (X k)) : 0 ≤ partitionZ m φ c W Wa N Λ := by
  unfold partitionZ
  exact Finset.sum_nonneg fun S _ => mul_nonneg
    (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun s _ => hWa k s)
    (integral_nonneg fun x => mul_nonneg
      (Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => hW k (x k l))
      (interaction_nonneg _ _))

/-- The hypotheses (H1) to (H4) and (C) of Theorem A, with the contours `Γ_k = X k` and the weight
spaces `(X k, m k)`.  (H1): the trial measures `ρ p j` (the trial of plane `p` is
`τ_p = ∑_j w p j ρ p j`) have the ball majorant (Hölder continuity of the potentials).  (H2):
`Φ_k ≥ ℓ_k` almost everywhere for `m k`.  (H3): `∫ e^{-θ(Φ_k - ℓ_k)} (1+‖φ‖)^Γ < ∞`.  (H4): atoms, with the one-sided
Riemann sums of `(ℓ_k - A_k)₊` bounded by `n (d_k + δ)`.  (C): clearance `d₀`. -/
structure WeakHyp (m : ∀ k, Measure (X k)) (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ)
    (V a : ∀ k, X k → ℝ) (ρ : P → J → Measure ℂ) (w : P → J → ℝ) (b A α : ℝ)
    (T ℓ d : κ → ℝ) (N : ℕ → κ → ℕ) (CN : ℝ) (Λ : ℕ → ∀ k, Finset (X k)) (C0 RΛ d0 : ℝ) :
    Prop where
  b_pos : 0 < b
  α_pos : 0 < α
  A_nonneg : 0 ≤ A
  ball : ∀ p j, BallMajA (ρ p j) b A α
  neutral : ∀ p, ∑ j, w p j * (ρ p j).real Set.univ = ∑ k, c p k * T k
  N_close : ∀ (n : ℕ) k, |(N n k : ℝ) - n * T k| ≤ CN
  CN_nonneg : 0 ≤ CN
  φ_meas : ∀ p k, Measurable (φ p k)
  V_meas : ∀ k, Measurable (V k)
  H2 : ∀ k, ∀ᵐ x ∂(m k), ℓ k ≤ fieldPhi V c w ρ φ k x
  H3 : ∃ θ > 0, ∀ k, Integrable (fun x => Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
    ∏ p, (1 + ‖φ p k x‖) ^ defectBound c CN) (m k)
  atoms_card : ∀ (n : ℕ) k, ((Λ n k).card : ℝ) ≤ C0 * n
  C0_nonneg : 0 ≤ C0
  atoms_bdd : ∀ (n : ℕ) k s, s ∈ Λ n k → ∀ p, ‖φ p k s‖ ≤ RΛ
  H4 : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k,
    ∑ s ∈ Λ n k, max (ℓ k - fieldPhi a c w ρ φ k s) 0 ≤ n * (d k + δ)
  d0_pos : 0 < d0
  clear : ∀ p k l x y, c p k * c p l < 0 → d0 ≤ ‖φ p k x - φ p l y‖

/-- **Theorem A, partition-function bound.**  Under `WeakHyp`, for every `δ > 0` there are constants
with `𝒵_n ≤ exp (-n² (D - |κ| δ) + c₁ n log n + c₂ n + c₃)` for all large `n`, `D = dualValue`. -/
theorem Z_bound (m : ∀ k, Measure (X k)) [∀ k, SigmaFinite (m k)] (φ : P → ∀ k, X k → ℂ)
    (c : P → κ → ℝ) (V a : ∀ k, X k → ℝ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α : ℝ} (T ℓ d : κ → ℝ)
    (N : ℕ → κ → ℕ) {CN : ℝ} (Λ : ℕ → ∀ k, Finset (X k)) {C0 RΛ d0 : ℝ}
    (h : WeakHyp m φ c V a ρ w b A α T ℓ d N CN Λ C0 RΛ d0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c1 c2 c3 : ℝ, ∀ᶠ n : ℕ in atTop,
      partitionZ m φ c (fun k x => Real.exp (-(n : ℝ) * V k x))
          (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n) ≤
        Real.exp (-(n : ℝ) ^ 2 * (dualValue T ℓ d (Qval w ρ) - Fintype.card κ * δ) +
          (c1 * n * Real.log n + c2 * n + c3)) := by
  obtain ⟨θ, hθ, hint⟩ := h.H3
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = defectBound c CN := ⟨_, rfl⟩
  rw [← hΓ] at hint
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓ]; exact Finset.sum_nonneg fun p _ => sq_nonneg _
  obtain ⟨Ck, hCk⟩ : ∃ Ck : κ → ℝ, ∀ k, Ck k = ∫ x, Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
      ∏ p, (1 + ‖φ p k x‖) ^ Γ ∂(m k) := ⟨_, fun _ => rfl⟩
  have hCk0 : ∀ k, 0 ≤ Ck k := fun k => by
    rw [hCk]
    exact integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun p _ =>
      Real.rpow_nonneg (by linarith [norm_nonneg (φ p k x)]) _)
  obtain ⟨Cp, hCp⟩ : ∃ Cp : κ → ℝ, ∀ k, Cp k = Ck k + 1 := ⟨_, fun _ => rfl⟩
  have hCp1 : ∀ k, 1 ≤ Cp k := fun k => by rw [hCp]; linarith [hCk0 k]
  obtain ⟨Mpi, hMpi⟩ : ∃ Mpi : ℝ, Mpi = ((1 + max RΛ 0) ^ Γ) ^ Fintype.card P := ⟨_, rfl⟩
  have hMpi0 : 0 ≤ Mpi := by
    rw [hMpi]; exact pow_nonneg (Real.rpow_nonneg (by positivity) _) _
  obtain ⟨c1, c3a, hlogB⟩ := logB_le c ρ w (A := A) h.α_pos h.A_nonneg T h.CN_nonneg
  obtain ⟨q, hq⟩ : ∃ q : κ → ℝ, ∀ k, q k = CN * |ℓ k| + |T k| * Real.log (Cp k) +
      C0 * Real.log (2 * max 1 (Mpi / Cp k)) := ⟨_, fun _ => rfl⟩
  refine ⟨c1, ∑ k, q k, c3a + Real.log (2 + b) * Γ + CN * ∑ k, Real.log (Cp k), ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈θ⌉₊,
    eventually_ge_atTop ⌈(2 / d0) ^ (α / 2)⌉₊, h.H4 δ hδ] with n hn1 hnθ hnε hH4
  have hnn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hα := h.α_pos
  have hθn : θ ≤ (n : ℝ) := (Nat.le_ceil θ).trans (by exact_mod_cast hnθ)
  set ε : ℝ := (((n : ℝ) ^ (2 / α))⁻¹) with hεdef
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hrpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / α) :=
    Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact inv_le_one_of_one_le₀ hrpow1
  have hε2 : 2 * ε ≤ d0 := by
    have hd0 := h.d0_pos
    have hge : (2 / d0) ^ (α / 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnε)
    have h1 : 2 / d0 ≤ (n : ℝ) ^ (2 / α) := by
      have := Real.rpow_le_rpow (by positivity) hge (by positivity : (0 : ℝ) ≤ 2 / α)
      rwa [← Real.rpow_mul (by positivity), show α / 2 * (2 / α) = 1 by field_simp,
        Real.rpow_one] at this
    have h2 : ε ≤ d0 / 2 := by
      rw [hεdef]
      calc ((n : ℝ) ^ (2 / α))⁻¹ ≤ (2 / d0)⁻¹ := inv_anti₀ (by positivity) h1
        _ = d0 / 2 := inv_div _ _
    linarith
  set γ : ℝ := gammaDef c (N n) ρ w (n : ℝ) with hγ
  have hγΓ : γ ≤ Γ := by
    rw [hγ, hΓ]; exact gammaDef_le c (N n) ρ w hnn0 T CN h.neutral (h.N_close n)
  have hγ0 : 0 ≤ γ := Finset.sum_nonneg fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbase : ∀ k x p, 0 ≤ 1 + ‖φ p k x‖ := fun k x p => by linarith [norm_nonneg (φ p k x)]
  have hdom : ∀ k, ∀ᵐ x ∂(m k), Real.exp (-(n : ℝ) * fieldPhi V c w ρ φ k x) * ∏ p, (1 + ‖φ p k x‖) ^ γ ≤
      Real.exp (-(n : ℝ) * ℓ k) * (Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
        ∏ p, (1 + ‖φ p k x‖) ^ Γ) := by
    intro k
    filter_upwards [h.H2 k] with x hΦ
    have h1 : Real.exp (-(n : ℝ) * fieldPhi V c w ρ φ k x) ≤
        Real.exp (-(n : ℝ) * ℓ k) * Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr hθn) (sub_nonneg.mpr hΦ)]
    have h2 : ∏ p, (1 + ‖φ p k x‖) ^ γ ≤ ∏ p, (1 + ‖φ p k x‖) ^ Γ :=
      Finset.prod_le_prod₀ (fun p _ => Real.rpow_nonneg (hbase k x p) _)
        (fun p _ => Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (φ p k x)]) hγΓ)
    calc _ ≤ (Real.exp (-(n : ℝ) * ℓ k) * Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k))) *
          ∏ p, (1 + ‖φ p k x‖) ^ Γ :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hbase k x p) _)
          (by positivity)
      _ = _ := by ring
  have hintW : ∀ k, Integrable (fun x => Real.exp (-(n : ℝ) * V k x) *
      siteWt ρ w φ c (n : ℝ) γ k x) (m k) := by
    intro k
    refine Integrable.mono' ((hint k).const_mul (Real.exp (-(n : ℝ) * ℓ k))) ?_ ?_
    · exact ((Real.measurable_exp.comp (measurable_const.mul (h.V_meas k))).mul
        (measurable_siteWt ρ w φ h.φ_meas c _ _ k)).aestronglyMeasurable
    · filter_upwards [hdom k] with x hdomX
      rw [weight_eq, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hbase k x p) _))]
      exact hdomX
  have hPk : ∀ k, ∫ x, Real.exp (-(n : ℝ) * V k x) * siteWt ρ w φ c (n : ℝ) γ k x ∂(m k) ≤
      Cp k * Real.exp (-(n : ℝ) * ℓ k) := by
    intro k
    have h1 : ∫ x, Real.exp (-(n : ℝ) * V k x) * siteWt ρ w φ c (n : ℝ) γ k x ∂(m k) ≤
        ∫ x, Real.exp (-(n : ℝ) * ℓ k) * (Real.exp (-θ * (fieldPhi V c w ρ φ k x - ℓ k)) *
          ∏ p, (1 + ‖φ p k x‖) ^ Γ) ∂(m k) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le
        (siteWt_nonneg _ _ _ _ _ _ _ _)) ((hint k).const_mul _) ?_
      filter_upwards [hdom k] with x hdomX
      beta_reduce
      rw [weight_eq]; exact hdomX
    rw [integral_const_mul, ← hCk k] at h1
    calc _ ≤ Real.exp (-(n : ℝ) * ℓ k) * Ck k := h1
      _ ≤ Real.exp (-(n : ℝ) * ℓ k) * (Ck k + 1) := by
          nlinarith [Real.exp_pos (-(n : ℝ) * ℓ k)]
      _ = Cp k * Real.exp (-(n : ℝ) * ℓ k) := by rw [hCp]; ring
  have hZ := partitionZ_le m c φ ρ w (b := b) (A := A) (α := α) (K := (n : ℝ)) (ε := ε)
    h.b_pos h.ball hnn0 hε0
    (fun p k l x y hneg => by have := h.clear p k l x y hneg; linarith)
    (fun k x => Real.exp (-(n : ℝ) * V k x)) (fun k x => Real.exp (-(n : ℝ) * a k x))
    (fun k x => (Real.exp_pos _).le) (fun k x => (Real.exp_pos _).le) (N n) (Λ n)
    (fun k => Cp k * Real.exp (-(n : ℝ) * ℓ k))
    (fun k => mul_pos (by linarith [hCp1 k]) (Real.exp_pos _)) hintW hPk
  have hspec : ∀ k, (Cp k * Real.exp (-(n : ℝ) * ℓ k)) ^ N n k *
      ∏ s ∈ Λ n k, (1 + Real.exp (-(n : ℝ) * a k s) * siteWt ρ w φ c (n : ℝ) γ k s /
        (Cp k * Real.exp (-(n : ℝ) * ℓ k))) ≤
      Real.exp (-(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
        ((n : ℝ) * q k + CN * Real.log (Cp k))) := by
    intro k
    rw [hq k]
    refine species_le (M := Mpi) (ℓ := ℓ k) (T := T k) (d := d k) (δ := δ) (C0 := C0)
      (CN := CN) (n := (n : ℝ)) (Λ n k) (fun s => fieldPhi a c w ρ φ k s)
      (fun s => Real.exp (-(n : ℝ) * a k s) * siteWt ρ w φ c (n : ℝ) γ k s)
      (fun s => mul_nonneg (Real.exp_pos _).le (siteWt_nonneg _ _ _ _ _ _ _ _)) (hCp1 k)
      (N n k) hnn0 ?_ (h.N_close n k) h.C0_nonneg (h.atoms_card n k) (hH4 k)
    intro s hs
    rw [weight_eq]
    have hprod : ∏ p, (1 + ‖φ p k s‖) ^ γ ≤ Mpi := by
      have e : ∏ p : P, ((1 + max RΛ 0) ^ Γ) = Mpi := by
        rw [hMpi, Finset.prod_const, Finset.card_univ]
      rw [← e]
      refine Finset.prod_le_prod₀ (fun p _ => Real.rpow_nonneg (hbase k s p) _) (fun p _ => ?_)
      calc (1 + ‖φ p k s‖) ^ γ ≤ (1 + ‖φ p k s‖) ^ Γ :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (φ p k s)]) hγΓ
        _ ≤ (1 + max RΛ 0) ^ Γ := Real.rpow_le_rpow (hbase k s p)
            (by linarith [h.atoms_bdd n k s hs p, le_max_left RΛ 0]) hΓ0
    calc Real.exp (-(n : ℝ) * fieldPhi a c w ρ φ k s) * ∏ p, (1 + ‖φ p k s‖) ^ γ
        ≤ Real.exp (-(n : ℝ) * fieldPhi a c w ρ φ k s) * Mpi :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = _ := by ring
  have hfacnn : ∀ k, 0 ≤ (Cp k * Real.exp (-(n : ℝ) * ℓ k)) ^ N n k *
      ∏ s ∈ Λ n k, (1 + Real.exp (-(n : ℝ) * a k s) * siteWt ρ w φ c (n : ℝ) γ k s /
        (Cp k * Real.exp (-(n : ℝ) * ℓ k))) := fun k => by
    have hP : 0 < Cp k * Real.exp (-(n : ℝ) * ℓ k) :=
      mul_pos (by linarith [hCp1 k]) (Real.exp_pos _)
    exact mul_nonneg (pow_nonneg hP.le _) (Finset.prod_nonneg fun s _ => by
      have := div_nonneg (mul_nonneg (Real.exp_pos (-(n : ℝ) * a k s)).le
        (siteWt_nonneg ρ w φ c (n : ℝ) γ k s)) hP.le
      linarith)
  have hprodle := Finset.prod_le_prod₀ (fun k (_ : k ∈ Finset.univ) => hfacnn k)
    (fun k _ => hspec k)
  have hBe : 0 ≤ Real.exp (logB c (N n) ρ w A α (n : ℝ) ε) * (1 + b + ε) ^ γ :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [h.b_pos]) _)
  have hZ2 := hZ.trans (mul_le_mul_of_nonneg_left hprodle hBe)
  rw [← Real.exp_sum] at hZ2
  have hB : Real.exp (logB c (N n) ρ w A α (n : ℝ) ε) ≤
      Real.exp ((n : ℝ) ^ 2 * Qval w ρ + c1 * n * Real.log n + c3a) :=
    Real.exp_le_exp.mpr (hlogB n (N n) hn1 (h.N_close n))
  have hrp : (1 + b + ε) ^ γ ≤ Real.exp (Real.log (2 + b) * Γ) := by
    calc (1 + b + ε) ^ γ ≤ (2 + b) ^ γ :=
          Real.rpow_le_rpow (by linarith [h.b_pos]) (by linarith) hγ0
      _ ≤ (2 + b) ^ Γ := Real.rpow_le_rpow_of_exponent_le (by linarith [h.b_pos]) hγΓ
      _ = Real.exp (Real.log (2 + b) * Γ) := Real.rpow_def_of_pos (by linarith [h.b_pos]) Γ
  have hSigE : ∑ k, (-(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
      ((n : ℝ) * q k + CN * Real.log (Cp k))) =
      -(n : ℝ) ^ 2 * (∑ k, T k * ℓ k) + (n : ℝ) ^ 2 * (∑ k, d k) +
        (n : ℝ) ^ 2 * (Fintype.card κ * δ) + (n : ℝ) * (∑ k, q k) +
        CN * ∑ k, Real.log (Cp k) := by
    have e : ∀ k, -(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
        ((n : ℝ) * q k + CN * Real.log (Cp k)) =
        -(n : ℝ) ^ 2 * (T k * ℓ k) + (n : ℝ) ^ 2 * d k + (n : ℝ) ^ 2 * δ + (n : ℝ) * q k +
          CN * Real.log (Cp k) := fun k => by ring
    rw [Finset.sum_congr rfl (fun k _ => e k)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  calc _ ≤ Real.exp (logB c (N n) ρ w A α (n : ℝ) ε) * (1 + b + ε) ^ γ *
        Real.exp (∑ k, (-(n : ℝ) ^ 2 * T k * ℓ k + (n : ℝ) ^ 2 * (d k + δ) +
          ((n : ℝ) * q k + CN * Real.log (Cp k)))) := hZ2
    _ ≤ Real.exp ((n : ℝ) ^ 2 * Qval w ρ + c1 * n * Real.log n + c3a) *
        Real.exp (Real.log (2 + b) * Γ) * Real.exp (∑ k, (-(n : ℝ) ^ 2 * T k * ℓ k +
          (n : ℝ) ^ 2 * (d k + δ) + ((n : ℝ) * q k + CN * Real.log (Cp k)))) :=
        mul_le_mul (mul_le_mul hB hrp (Real.rpow_nonneg (by linarith [h.b_pos]) _)
          (Real.exp_pos _).le) le_rfl (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, hSigE]
        congr 1
        unfold dualValue
        ring

/-- **Theorem A (weak duality, vector species, multiple planes, atom sets, any contour).**
Under `WeakHyp` (the paper's (H1) to (H4) and (C)) and (REP), `|Δ_n| ≤ e^{κ_n n²} A_n 𝒵_n` with
`limsup κ_n ≤ κ₀` and `log A_n = o(n²)`, one has for every `ε > 0` and all large `n`
`|Δ_n(u)| ≤ exp (-(D - κ₀ - ε) n²)`, uniformly in the parameter `u`; here
`D = dualValue T ℓ d (Qval w ρ) = ∑_k T_k ℓ_k - 𝒬(σ) - d(σ, ℓ)`.  This is the statement
`limsup n⁻² log |Δ_n| ≤ -D + κ₀`. -/
theorem weak_duality_vector (m : ∀ k, Measure (X k)) [∀ k, SigmaFinite (m k)]
    (φ : P → ∀ k, X k → ℂ) (c : P → κ → ℝ) (V a : ∀ k, X k → ℝ) (ρ : P → J → Measure ℂ)
    [∀ p j, IsFiniteMeasure (ρ p j)] (w : P → J → ℝ) {b A α : ℝ} (T ℓ d : κ → ℝ)
    (N : ℕ → κ → ℕ) {CN : ℝ} (Λ : ℕ → ∀ k, Finset (X k)) {C0 RΛ d0 : ℝ}
    (h : WeakHyp m φ c V a ρ w b A α T ℓ d N CN Λ C0 RΛ d0)
    {U : Type*} (Δ : ℕ → U → ℝ) (Dom : ℕ → U → Prop) (κn An : ℕ → ℝ) (κ0 : ℝ)
    (hκ : ∀ η > 0, ∀ᶠ n : ℕ in atTop, κn n ≤ κ0 + η)
    (hA : ∀ η > 0, ∀ᶠ n : ℕ in atTop, An n ≤ Real.exp (η * (n : ℝ) ^ 2))
    (hA0 : ∀ n, 0 ≤ An n)
    (hREP : ∀ (n : ℕ) u, Dom n u → ‖Δ n u‖ ≤ Real.exp (κn n * (n : ℝ) ^ 2) * An n *
      partitionZ m φ c (fun k x => Real.exp (-(n : ℝ) * V k x))
        (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ u, Dom n u →
      ‖Δ n u‖ ≤ Real.exp (-(dualValue T ℓ d (Qval w ρ) - κ0 - ε) * (n : ℝ) ^ 2) := by
  intro ε hε
  have hcard : (0 : ℝ) < Fintype.card κ + 1 := by positivity
  have hδ : 0 < ε / (2 * (Fintype.card κ + 1)) := by positivity
  obtain ⟨c1, c2, c3, hZ⟩ := Z_bound m φ c V a ρ w T ℓ d N Λ h hδ
  filter_upwards [hZ, hκ (ε / 6) (by positivity), hA (ε / 6) (by positivity),
    eventually_remainder_le c1 c2 c3 (by positivity : 0 < ε / 6)] with n hZn hκn hAn hrem u hu
  have hZ0 : 0 ≤ partitionZ m φ c (fun k x => Real.exp (-(n : ℝ) * V k x))
      (fun k x => Real.exp (-(n : ℝ) * a k x)) (N n) (Λ n) :=
    partitionZ_nonneg m φ c _ _ (fun k x => (Real.exp_pos _).le) (fun k x => (Real.exp_pos _).le)
      (N n) (Λ n)
  have hsmall : (Fintype.card κ : ℝ) * (ε / (2 * (Fintype.card κ + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hε, (Nat.cast_nonneg (Fintype.card κ) : (0 : ℝ) ≤ Fintype.card κ)]
  calc ‖Δ n u‖ ≤ Real.exp (κn n * (n : ℝ) ^ 2) * An n * _ := hREP n u hu
    _ ≤ Real.exp ((κ0 + ε / 6) * (n : ℝ) ^ 2) * Real.exp (ε / 6 * (n : ℝ) ^ 2) *
        Real.exp (-(n : ℝ) ^ 2 * (dualValue T ℓ d (Qval w ρ) -
          Fintype.card κ * (ε / (2 * (Fintype.card κ + 1)))) +
          (c1 * n * Real.log n + c2 * n + c3)) :=
        mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκn
          (sq_nonneg _))) hAn (hA0 n) (Real.exp_pos _).le) hZn hZ0 (by positivity)
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hrem, mul_le_mul_of_nonneg_left hsmall (sq_nonneg (n : ℝ))]

end Weak

end CatalanCore.Decay.TheoremA
