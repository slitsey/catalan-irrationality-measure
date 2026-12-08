module

public import CatalanCore.Decay.ComplexEnergy

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!# DF08 (trial), P3 pieces (iii): continuity of the log potential under a ball majorant

General lemmas about `BallMajA` measures, no `EP`: they feed `TrialForm.ball_of_localCheck` and
`TrialForm.H4_of_ball`.
-/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.ComplexEnergy

section Potential

variable {σ : Measure ℂ} {b A α : ℝ}

/-- The truncated potential `∫ log max(‖t - u‖, ε) dσ(u)`. -/
noncomputable def potTrunc (σ : Measure ℂ) (ε : ℝ) (t : ℂ) : ℝ :=
  ∫ u, Real.log (max ‖t - u‖ ε) ∂σ

theorem log_norm_eq_trunc (t u : ℂ) {ε : ℝ} (hε : 0 < ε) (hne : t ≠ u) :
    Real.log ‖t - u‖ = Real.log (max ‖t - u‖ ε) - regC t ε u := by
  have hn : 0 < ‖t - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  unfold regC
  rw [Real.posLog_apply]
  rcases le_total ‖t - u‖ ε with h | h
  · rw [max_eq_right h, max_eq_right]
    · rw [Real.log_div hε.ne' hn.ne']; ring
    · exact Real.log_nonneg ((one_le_div hn).mpr h)
  · rw [max_eq_left h, max_eq_left]
    · simp
    · exact Real.log_nonpos (div_pos hε hn).le ((div_le_one hn).mpr h)

theorem continuous_potTrunc (hσ : BallMajA σ b A α) [IsFiniteMeasure σ] {ε : ℝ} (hε : 0 < ε) :
    Continuous (potTrunc σ ε) := by
  rw [continuous_iff_continuousAt]
  intro t0
  set R : ℝ := ‖t0‖ + 1 + b + ε with hR
  have hRpos : 0 < R := by have := hσ.b_pos; positivity
  refine continuousAt_of_dominated (bound := fun _ => |Real.log ε| + |Real.log R|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => by
      refine (Measurable.aestronglyMeasurable ?_)
      exact Real.measurable_log.comp ((measurable_const.sub measurable_id).norm.max measurable_const)
  · filter_upwards [Metric.ball_mem_nhds t0 zero_lt_one] with t ht
    filter_upwards [hσ.ae_mem] with u hu
    have hd : ‖t - u‖ ≤ R := by
      have h1 : ‖t - t0‖ < 1 := by simpa [dist_eq_norm] using ht
      calc ‖t - u‖ = ‖(t - t0) + t0 - u‖ := by ring_nf
        _ ≤ ‖t - t0‖ + ‖t0‖ + ‖u‖ := by
            calc _ ≤ ‖(t - t0) + t0‖ + ‖u‖ := norm_sub_le _ _
              _ ≤ _ := by linarith [norm_add_le (t - t0) t0]
        _ ≤ R := by rw [hR]; linarith
    have hm1 : ε ≤ max ‖t - u‖ ε := le_max_right _ _
    have hm2 : max ‖t - u‖ ε ≤ R := max_le hd (by rw [hR]; have := hσ.b_pos; linarith [norm_nonneg t0])
    have hl1 : Real.log ε ≤ Real.log (max ‖t - u‖ ε) := Real.log_le_log hε hm1
    have hl2 : Real.log (max ‖t - u‖ ε) ≤ Real.log R := Real.log_le_log (lt_of_lt_of_le hε hm1) hm2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [neg_abs_le (Real.log ε), le_abs_self (Real.log R), abs_nonneg (Real.log ε),
      abs_nonneg (Real.log R)]
  · exact integrable_const _
  · exact Eventually.of_forall fun u => by
      have : Continuous fun t : ℂ => Real.log (max ‖t - u‖ ε) := by
        refine Continuous.log ((continuous_id.sub continuous_const).norm.max continuous_const) ?_
        intro t
        exact (lt_of_lt_of_le hε (le_max_right _ _)).ne'
      exact this.continuousAt

theorem potC_sub_potTrunc (hσ : BallMajA σ b A α) [IsFiniteMeasure σ] {ε : ℝ} (hε : 0 < ε) (t : ℂ) :
    potC σ t = potTrunc σ ε t - ∫ u, regC t ε u ∂σ := by
  have hint : Integrable (fun u => Real.log (max ‖t - u‖ ε)) σ := by
    have h1 := integrable_log_norm_sub hσ t
    have h2 := integrable_regC hσ hε t
    refine (h1.add h2).congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hσ.singleton_zero t)] with u hu
    have hne : t ≠ u := fun h => hu (by simp [h])
    simp only [Pi.add_apply]
    rw [log_norm_eq_trunc t u hε hne]; ring
  unfold potC potTrunc
  rw [← integral_sub hint (integrable_regC hσ hε t)]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hσ.singleton_zero t)] with u hu
  have hne : t ≠ u := fun h => hu (by simp [h])
  exact log_norm_eq_trunc t u hε hne

/-- **(iii)** The log potential of a measure with a ball majorant is continuous. -/
theorem BallMajA.continuous_potC (hσ : BallMajA σ b A α) [IsFiniteMeasure σ] : Continuous (potC σ) := by
  have hbd : ∀ ε : ℝ, 0 < ε → ∀ t, |potC σ t - potTrunc σ ε t| ≤ A * ε ^ α / α := by
    intro ε hε t
    rw [potC_sub_potTrunc hσ hε t, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (integral_nonneg fun u => regC_nonneg t ε u)]
    exact integral_regC_le hσ hε t
  have hcont : ∀ ε : ℝ, 0 < ε → Continuous (potTrunc σ ε) := fun ε hε => continuous_potTrunc hσ hε
  rw [continuous_iff_continuousAt]
  intro t0
  rw [Metric.continuousAt_iff]
  intro e he
  have hα := hσ.α_pos
  -- pick ε with A ε^α / α < e / 3
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ A * ε ^ α / α < e / 3 := by
    have ht : Tendsto (fun ε : ℝ => A * ε ^ α / α) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ε ^ α) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto
        rw [Real.zero_rpow hα.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using (h1.const_mul A).div_const α
    obtain ⟨ε, hε1, hε2⟩ := ((ht.eventually (gt_mem_nhds (show (0:ℝ) < e / 3 by positivity))).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, hε2, hε1⟩
  obtain ⟨δ, hδ, hδt⟩ := Metric.continuousAt_iff.mp (hcont ε hε).continuousAt (e / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have h3 := hδt ht
  rw [Real.dist_eq] at h3 ⊢
  have h1 := hbd ε hε t
  have h2 := hbd ε hε t0
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end Potential

/-! ## (ii) The push-forward of a ball majorant -/

section PushForward

variable {σ : Measure ℂ} {b A α : ℝ}

/-- **(ii)** The push-forward of a measure with a ball majorant under a measurable map `φ` whose preimage of
every ball (within the support disc) is covered by `N` balls of radius `K r^(1/m)` has a ball majorant with
exponent `α / m`. (For a rational map pole-free on the disc, the cover is the `N = deg` roots of `φ - c`;
for `|φ z - φ w| ≥ c |z - w|^m` it is `N = 1`, `K = (2/c)^(1/m)`.) -/
theorem BallMajA.map_cover (hσ : BallMajA σ b A α) {φ : ℂ → ℂ} (hφ : Measurable φ) {b' : ℝ} (hb' : 0 < b')
    (hsupp : ∀ z ∈ Metric.closedBall (0 : ℂ) b, φ z ∈ Metric.closedBall (0 : ℂ) b')
    {N : ℕ} {K m : ℝ} (hK : 0 < K) (hm : 0 < m)
    (hcover : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → ∃ z : Finset ℂ, z.card ≤ N ∧
      φ ⁻¹' Metric.closedBall c r ∩ Metric.closedBall 0 b ⊆ ⋃ i ∈ z, Metric.closedBall i (K * r ^ (1 / m))) :
    BallMajA (Measure.map φ σ) b' (N * (A * K ^ α)) (α / m) where
  b_pos := hb'
  A_nonneg := by have := hσ.A_nonneg; positivity
  α_pos := div_pos hσ.α_pos hm
  supp := by
    rw [Measure.map_apply hφ (measurableSet_closedBall.compl)]
    refine measure_mono_null (fun z hz => ?_) hσ.supp
    by_contra hzb
    exact hz (hsupp z (by simpa using hzb))
  maj := by
    intro c r hr
    rw [Measure.map_apply hφ measurableSet_closedBall]
    obtain ⟨z, hzc, hz⟩ := hcover c r hr
    have h1 : σ (φ ⁻¹' Metric.closedBall c r) ≤
        σ (φ ⁻¹' Metric.closedBall c r ∩ Metric.closedBall 0 b) := by
      refine (measure_le_inter_add_diff σ (φ ⁻¹' Metric.closedBall c r) (Metric.closedBall 0 b)).trans ?_
      rw [measure_mono_null (Set.diff_subset_compl _ _) hσ.supp, add_zero]
    have hr1 : 0 ≤ K * r ^ (1 / m) := by positivity
    have h2 : σ (⋃ i ∈ z, Metric.closedBall i (K * r ^ (1 / m))) ≤
        N * ENNReal.ofReal (A * (K * r ^ (1 / m)) ^ α) := by
      refine (measure_biUnion_finset_le z _).trans ?_
      calc ∑ i ∈ z, σ (Metric.closedBall i (K * r ^ (1 / m)))
          ≤ ∑ i ∈ z, ENNReal.ofReal (A * (K * r ^ (1 / m)) ^ α) :=
            Finset.sum_le_sum fun i _ => hσ.maj _ _ hr1
        _ = z.card * ENNReal.ofReal (A * (K * r ^ (1 / m)) ^ α) := by simp
        _ ≤ N * ENNReal.ofReal (A * (K * r ^ (1 / m)) ^ α) := by gcongr
    refine h1.trans ((measure_mono hz).trans (h2.trans (le_of_eq ?_)))
    have hA := hσ.A_nonneg
    have : A * (K * r ^ (1 / m)) ^ α = A * K ^ α * r ^ (α / m) := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hr, one_div, inv_mul_eq_div]; ring
    rw [this, show ((N : ℝ) * (A * K ^ α)) * r ^ (α / m) = N * (A * K ^ α * r ^ (α / m)) by ring,
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

end PushForward

end CatalanCore.Uniform.Decay.Machine
