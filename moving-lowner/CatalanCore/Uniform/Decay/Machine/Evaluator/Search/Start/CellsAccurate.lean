module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Certificate
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux
open Filter Topology

 theorem normMaxC_pos {z : ℂ} (hz : z ≠ 0) : 0 < normMaxC z := by
  by_contra h
  have hn : normMaxC z ≤ 0 := le_of_not_gt h
  have hr : |z.re| ≤ 0 := (le_max_left _ _).trans hn
  have hi : |z.im| ≤ 0 := (le_max_right _ _).trans hn
  apply hz
  apply Complex.ext
  · exact abs_eq_zero.mp (le_antisymm hr (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))

 theorem compact_polynomial_lower {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ) (t : ℝ)
    {K : Set ℂ} (hK : IsCompact K) (hne : ∀ z ∈ K, polyVal p x t z ≠ 0) :
    ∃ μ > (0 : ℝ), ∀ z ∈ K, μ ≤ normMaxC (polyVal p x t z) := by
  by_cases hem : K.Nonempty
  · have hc : Continuous (fun z : ℂ => normMaxC (polyVal p x t z)) :=
      normMaxC_continuous.comp ((polyVal_continuous p).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hem hc.continuousOn
    exact ⟨_, normMaxC_pos (hne z hz), hmin⟩
  · exact ⟨1, by norm_num, fun z hz => (hem ⟨z, hz⟩).elim⟩

 theorem norm1C_le_two_norm (z : ℂ) : norm1C z ≤ 2 * ‖z‖ := by
  have hr := Complex.abs_re_le_norm z
  have hi := Complex.abs_im_le_norm z
  dsimp [norm1C]
  linarith

 theorem cells_eventually {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (z₀ : ℂ)
    {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hρΔ : 4 * ρ < 3 * Δ)
    (hgap : ∀ z, polyVal A.P x (1 / 2) z = 0 → z ≠ z₀ →
      ‖z₀ - toC A.y₀‖ + 3 * Δ < ‖z - toC A.y₀‖)
    (c : ℕ → Gaussian) (R : ℕ → ℚ)
    (hc : Tendsto (fun M => toC (c M)) atTop (𝓝 z₀))
    (hR : Tendsto (fun M => (R M : ℝ)) atTop (𝓝 (‖z₀ - toC A.y₀‖ + 2 * ρ))) :
    ∀ᶠ M : ℕ in atTop, ∀ i j : Fin (M + 1),
      sq (sub (node A.y₀ M (R M) i j) A.y₀) > (R M + 4 * R M / M) ^ 2 ∨
      ((4 * R M / M : ℚ) ≤ 5 * ρ ∧
        (sq (sub (node A.y₀ M (R M) i j) (c M)) : ℝ) ≤ (5 * ρ - ((4 * R M / M : ℚ) : ℝ)) ^ 2) ∨
      realDev A.P (x, 0) (1 / 2) (abs1 (node A.y₀ M (R M) i j)) (4 * R M / M) <
        normMaxC (polyVal A.P x (1 / 2) (toC (node A.y₀ M (R M) i j))) := by
  let d := ‖z₀ - toC A.y₀‖
  let K : Set ℂ := Metric.closedBall (toC A.y₀) (d + 4 * ρ) ∩ {z | ρ ≤ ‖z - z₀‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hnone : ∀ z ∈ K, polyVal A.P x (1 / 2) z ≠ 0 := by
    intro z hz hz0
    have hzn : z ≠ z₀ := by
      intro he
      subst z
      have hh : ρ ≤ 0 := by simpa using hz.2
      linarith
    have hdist : ‖z - toC A.y₀‖ ≤ d + 4 * ρ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.1
    have hg := hgap z hz0 hzn
    dsimp [d] at hdist
    linarith
  obtain ⟨μ, hμ, hlower⟩ := compact_polynomial_lower A.P x (1 / 2) hK hnone
  let B : ℝ := 2 * (d + 4 * ρ + ‖toC A.y₀‖)
  have hB : 0 ≤ B := by dsimp [B, d]; positivity
  let σ (M : ℕ) : ℝ := ((4 * R M / M : ℚ) : ℝ)
  have hσ : Tendsto σ atTop (𝓝 0) := by
    dsimp [σ]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    exact (tendsto_const_nhds.mul hR).div_atTop tendsto_natCast_atTop_atTop
  have hdev : Tendsto (fun M => absVal A.P (fun k => |x k|) (1 / 2) (B + σ M) -
      absVal A.P (fun k => |x k|) (1 / 2) B) atTop (𝓝 0) := by
    have hcont : Continuous (fun s : ℝ => absVal A.P (fun k => |x k|) (1 / 2) (B + s) -
        absVal A.P (fun k => |x k|) (1 / 2) B) :=
      ((absVal_continuous A.P).comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.add continuous_id)))).sub continuous_const
    have he := hcont.continuousAt.tendsto.comp hσ
    simpa only [Function.comp_def, add_zero, sub_self] using he
  have hcc : Tendsto (fun M => ‖toC (c M) - z₀‖) atTop (𝓝 0) := by
    have he := (hc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => z₀) atTop (𝓝 z₀))).norm
    simpa only [sub_self, norm_zero] using he
  have hrpos : ∀ᶠ M in atTop, 0 < (R M : ℝ) :=
    tendsto_const_nhds.eventually_lt hR (by positivity)
  have hrad : ∀ᶠ M in atTop, (R M : ℝ) + σ M < d + 4 * ρ := by
    apply (hR.add hσ).eventually_lt tendsto_const_nhds
    dsimp [d]
    linarith
  filter_upwards [eventually_ge_atTop 1, hrpos, hrad,
    hσ.eventually_lt tendsto_const_nhds hρ,
    hcc.eventually_lt tendsto_const_nhds hρ,
    hdev.eventually_lt tendsto_const_nhds hμ] with M hM hRM hrad hσρ hcρ hdevμ
  intro i j
  let κ := node A.y₀ M (R M) i j
  have hσ0 : 0 ≤ σ M := by
    dsimp [σ]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    positivity
  by_cases ho : sq (sub κ A.y₀) > (R M + 4 * R M / M) ^ 2
  · exact Or.inl ho
  have hsq0 := sq_toC (sub κ A.y₀)
  rw [toC_sub] at hsq0
  have hsqR : ‖toC κ - toC A.y₀‖ ^ 2 ≤ ((R M : ℝ) + σ M) ^ 2 := by
    rw [← hsq0]
    have he := (Rat.cast_le (K := ℝ)).mpr (le_of_not_gt ho)
    norm_num only [Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at he
    dsimp [σ]
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using he
  have hnormR : ‖toC κ - toC A.y₀‖ ≤ (R M : ℝ) + σ M := by nlinarith [norm_nonneg (toC κ - toC A.y₀)]
  by_cases hi : (sq (sub κ (c M)) : ℝ) ≤ (5 * ρ - σ M) ^ 2
  · exact Or.inr (Or.inl ⟨by dsimp [σ] at *; linarith, hi⟩)
  have hsqc := sq_toC (sub κ (c M))
  rw [toC_sub] at hsqc
  have hfar : 5 * ρ - σ M < ‖toC κ - toC (c M)‖ := by nlinarith [norm_nonneg (toC κ - toC (c M))]
  have htri : ‖toC κ - toC (c M)‖ ≤ ‖toC κ - z₀‖ + ‖z₀ - toC (c M)‖ := by
    simpa only [dist_eq_norm] using dist_triangle (toC κ) z₀ (toC (c M))
  have hmem : toC κ ∈ K := by
    refine ⟨by simpa only [Metric.mem_closedBall, dist_eq_norm] using hnormR.trans hrad.le, ?_⟩
    have hcρ' : ‖z₀ - toC (c M)‖ < ρ := by simpa only [norm_sub_rev] using hcρ
    change ρ ≤ ‖toC κ - z₀‖
    linarith
  have hkn : ‖toC κ‖ ≤ d + 4 * ρ + ‖toC A.y₀‖ := by
    have he := norm_add_le (toC κ - toC A.y₀) (toC A.y₀)
    rw [sub_add_cancel] at he
    linarith
  have hwB : (abs1 κ : ℝ) ≤ B := by
    rw [← norm1C_toC]
    exact (norm1C_le_two_norm (toC κ)).trans (by dsimp [B]; linarith)
  have hinc := absVal_increment_mono A.P (X := fun k => |x k|) (Y := fun k => |x k|)
    (T := 1 / 2) (W := (abs1 κ : ℝ)) (V := B) (r := σ M)
    (fun k => abs_nonneg _) (fun _ => le_rfl) (by norm_num)
    (by dsimp [abs1]; positivity) hwB hσ0
  apply Or.inr
  apply Or.inr
  have hbound := hinc.trans_lt hdevμ
  have hl := hlower (toC κ) hmem
  simpa only [realDev, Pi.zero_apply, add_zero, σ, κ,
    Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using hbound.trans_le hl

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
