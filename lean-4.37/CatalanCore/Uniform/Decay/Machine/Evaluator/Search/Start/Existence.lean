module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.Sequences
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.SmallRadius
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Search.Start.CellsAccurate

@[expose] public section
set_option maxHeartbeats 800000
namespace CatalanCore.Uniform.Decay.Machine.Search.StartAux
open Filter Topology

 theorem strict_certificate_exists {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ} {y : ℝ → ℂ}
    (hy : A.IsBranch x y) : ∃ ρ₀ > (0 : ℝ), ∀ ρ : ℚ, 0 < ρ → (ρ : ℝ) ≤ ρ₀ →
      ∃ M : ℕ, 0 < M ∧ ∃ c ∈ candidates A.y₀ M, ∃ k ∈ List.range (3 * M ^ 2 + 1),
        0 < ((k : ℚ) / M) ∧ ρ ≤ (k : ℚ) / M ∧
        sq (sub c A.y₀) ≤ ((k : ℚ) / M - ρ) ^ 2 ∧
        StrictCertificate A M ρ ((k : ℚ) / M) c (x, 0) := by
  classical
  let z₀ := y (1 / 2)
  obtain ⟨Δ, hΔ, hgap⟩ := branch_root_gap hy
  obtain ⟨r₀, hr₀, hs₀⟩ := small_start_radius A x z₀
  refine ⟨min (Δ / 10) r₀, lt_min (by positivity) hr₀, ?_⟩
  intro ρ hρ hρ₀
  have hρr : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have hρΔ : 4 * (ρ : ℝ) < 3 * Δ := by
    have he := hρ₀.trans (min_le_left (Δ / 10) r₀)
    linarith
  have hslope₀ := hs₀ (ρ : ℝ) hρr.le (hρ₀.trans (min_le_right (Δ / 10) r₀))
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hroot : polyVal A.P x (1 / 2) z₀ = 0 := (hy.2.1 _ hhalf).1
  have hD : polyVal (derivY A.P) x (1 / 2) z₀ ≠ 0 := by
    have he := (hy.2.1 _ hhalf).2.1
    rw [(hasDerivAt_polyVal A.P x (1 / 2) z₀).deriv] at he
    exact he
  obtain ⟨c, hc, hcmem⟩ := centers_converge A.y₀ z₀
  obtain ⟨k, hR, hkmem⟩ := radii_converge (‖z₀ - toC A.y₀‖ + 2 * (ρ : ℝ)) (by positivity)
  let R : ℕ → ℚ := fun M => (k M : ℚ) / M
  have hcells := cells_eventually A x z₀ hρr hΔ hρΔ hgap c R hc hR
  have hpoly (p : List (Term n)) :
      Tendsto (fun M => polyVal p x (1 / 2) (toC (c M))) atTop (𝓝 (polyVal p x (1 / 2) z₀)) :=
    by
      have ht : Tendsto (fun M => (x, ((1 / 2 : ℝ), toC (c M)))) atTop
          (𝓝 (x, ((1 / 2 : ℝ), z₀))) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hc)
      have hv : Tendsto (fun u : (Fin n → ℝ) × ℝ × ℂ => polyVal p u.1 u.2.1 u.2.2)
          (𝓝 (x, ((1 / 2 : ℝ), z₀))) (𝓝 (polyVal p x (1 / 2) z₀)) :=
        (polyVal_continuous p).continuousAt
      have he := hv.comp ht
      simpa only [Function.comp_def] using he
  have hq := (hpoly (derivY A.P)).inv₀ hD
  have hqnorm := norm1C_continuous.continuousAt.tendsto.comp hq
  have hcnorm := norm1C_continuous.continuousAt.tendsto.comp hc
  have hdevW : Continuous (fun W : ℝ => realDev (derivY A.P) (x, 0) 1 W (5 * (ρ : ℝ))) := by
    have h1 : Continuous (fun W : ℝ => ((fun j => |x j|), ((1 : ℝ), W + 5 * (ρ : ℝ)))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.add continuous_const))
    have h0 : Continuous (fun W : ℝ => ((fun j => |x j|), ((1 : ℝ), W))) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    have he := ((absVal_continuous (derivY A.P)).comp h1).sub ((absVal_continuous (derivY A.P)).comp h0)
    convert he using 1
    funext W
    simp only [realDev, Pi.zero_apply, add_zero, Function.comp_def, Pi.sub_apply]
  have hdevlim := hdevW.continuousAt.tendsto.comp hcnorm
  have hslopelim := hqnorm.mul hdevlim
  simp only [Function.comp_def, norm1C_toC] at hslopelim
  have hslopes : ∀ᶠ M in atTop,
      norm1C ((polyVal (derivY A.P) x (1 / 2) (toC (c M)))⁻¹) *
        realDev (derivY A.P) (x, 0) 1 (abs1 (c M)) (5 * (ρ : ℝ)) < 1 / 16 :=
    hslopelim.eventually_lt tendsto_const_nhds (by linarith)
  have hreslim := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (8 / 7 : ℝ)) atTop (𝓝 (8 / 7 : ℝ))).mul hqnorm).mul
    (norm1C_continuous.continuousAt.tendsto.comp (hpoly A.P))
  have hreslim' : Tendsto (fun M => (8 / 7 : ℝ) *
      norm1C ((polyVal (derivY A.P) x (1 / 2) (toC (c M)))⁻¹) *
      norm1C (polyVal A.P x (1 / 2) (toC (c M)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hroot, norm1C, Complex.zero_re, Complex.zero_im, abs_zero, zero_add, mul_zero] using hreslim
  have hresiduals := hreslim'.eventually_lt tendsto_const_nhds hρr
  have hders := (hpoly (derivY A.P)).eventually_ne hD
  have hnormc := (hc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => toC A.y₀) atTop (𝓝 (toC A.y₀)))).norm
  have hgeo : ∀ᶠ M in atTop, ‖toC (c M) - toC A.y₀‖ + (ρ : ℝ) < (R M : ℝ) :=
    (hnormc.add tendsto_const_nhds).eventually_lt hR (by linarith)
  have hρR : ∀ᶠ M in atTop, (ρ : ℝ) < (R M : ℝ) :=
    tendsto_const_nhds.eventually_lt hR (by linarith [norm_nonneg (z₀ - toC A.y₀)])
  have hev : ∀ᶠ M in atTop, 0 < M ∧ ∃ c' ∈ candidates A.y₀ M, ∃ k' ∈ List.range (3 * M ^ 2 + 1),
      0 < ((k' : ℚ) / M) ∧ ρ ≤ (k' : ℚ) / M ∧
      sq (sub c' A.y₀) ≤ ((k' : ℚ) / M - ρ) ^ 2 ∧
      StrictCertificate A M ρ ((k' : ℚ) / M) c' (x, 0) := by
    filter_upwards [eventually_ge_atTop 1, hcmem, hkmem, hders, hslopes, hresiduals, hgeo, hρR, hcells]
      with M hM hcm hkm hd hs hr hg hρRM hcell
    refine ⟨hM, c M, hcm, k M, hkm, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (hρr.trans hρRM)
    · exact_mod_cast hρRM.le
    · have he := sq_toC (sub (c M) A.y₀)
      rw [toC_sub] at he
      apply (Rat.cast_le (K := ℝ)).mp
      rw [he]
      push_cast
      have hg' : ‖toC (c M) - toC A.y₀‖ + (ρ : ℝ) < (k M : ℝ) / M := by
        simpa only [R, Rat.cast_div, Rat.cast_natCast] using hg
      nlinarith [norm_nonneg (toC (c M) - toC A.y₀)]
    · refine ⟨hd, hs, ?_, ?_⟩
      · simpa only [realDev, Pi.zero_apply, add_zero, sub_self] using hr
      · intro i j
        rcases hcell i j with ho | hi | hz
        · exact Or.inl ho
        · apply Or.inr
          apply Or.inl
          exact_mod_cast hi
        · exact Or.inr (Or.inr hz)
  obtain ⟨M, hM⟩ := hev.exists
  exact ⟨M, hM⟩

end CatalanCore.Uniform.Decay.Machine.Search.StartAux
