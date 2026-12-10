module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RealDerivativeBound

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Set Metric Polynomial

theorem interval_disc_subset {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ closedBall (s : ℂ) ((1 - s) / 2)) :
    z ∈ ball (0 : ℂ) 1 ∧ z ∈ closedBall (0 : ℂ) 1 ∩ {w : ℂ | (-1 / 2 : ℝ) ≤ w.re} := by
  have hd : ‖z - (s : ℂ)‖ ≤ (1 - s) / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hz
  have hn : ‖z‖ ≤ ‖z - (s : ℂ)‖ + s := by
    calc
      _ = ‖(z - (s : ℂ)) + (s : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (s : ℂ)‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hn' : ‖z‖ < 1 := by linarith [hs.2]
  have hr : |z.re - s| ≤ ‖z - (s : ℂ)‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (s : ℂ))
  have hr' : (-1 / 2 : ℝ) ≤ z.re := by have hh := (abs_le.mp (hr.trans hd)).1; linarith [hs.1]
  exact ⟨by simpa only [mem_ball, dist_zero_right] using hn',
    ⟨by simpa only [mem_closedBall, dist_zero_right] using hn'.le, hr'⟩⟩

theorem weighted_deriv_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ {w : ℂ | (-1 / 2 : ℝ) ≤ w.re}, ‖f z‖ ≤ M)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ‖f (s : ℂ)‖ ≤ M ∧ (1 - s) * ‖deriv f (s : ℂ)‖ ≤ 2 * M := by
  have hr : 0 < (1 - s) / 2 := by linarith [hs.2]
  have hsub : closedBall (s : ℂ) ((1 - s) / 2) ⊆ ball (0 : ℂ) 1 :=
    fun z hz => (interval_disc_subset hs hz).1
  have hd : ‖deriv f (s : ℂ)‖ ≤ M / ((1 - s) / 2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hf.differentiableOn.diffContOnCl_ball hsub)
      (fun z hz => hM z (interval_disc_subset hs (sphere_subset_closedBall hz)).2)
  refine ⟨hM _ (interval_disc_subset hs (mem_closedBall_self hr.le)).2, ?_⟩
  have hh := (le_div_iff₀ hr).mp hd
  nlinarith

theorem exists_lipschitz_weighted_polynomial {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hc : ContinuousOn f (closedBall (0 : ℂ) 1 ∩ {w : ℂ | (-1 / 2 : ℝ) ≤ w.re}))
    (Q : Polynomial ℂ) : ∃ L : NNReal,
    LipschitzOnWith L (fun s : ℝ => (1 - (s : ℂ)) * f (s : ℂ) * Q.eval (s : ℂ)) (Icc (0 : ℝ) 1) := by
  have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ {w : ℂ | (-1 / 2 : ℝ) ≤ w.re}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
  let M : ℝ := max A 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ {w : ℂ | (-1 / 2 : ℝ) ≤ w.re}, ‖f z‖ ≤ M :=
    fun z hz => (hA z hz).trans (le_max_left _ _)
  have hQ : Continuous (fun s : ℝ => Q.eval (s : ℂ)) := Q.continuous.comp Complex.continuous_ofReal
  have hQ' : Continuous (fun s : ℝ => Q.derivative.eval (s : ℂ)) := Q.derivative.continuous.comp Complex.continuous_ofReal
  obtain ⟨A₁, hA₁⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hQ.continuousOn
  obtain ⟨A₂, hA₂⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hQ'.continuousOn
  let N : ℝ := max (max A₁ A₂) 0
  have hN0 : 0 ≤ N := le_max_right _ _
  have hN₁ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖Q.eval (s : ℂ)‖ ≤ N :=
    (hA₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hN₂ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖Q.derivative.eval (s : ℂ)‖ ≤ N :=
    (hA₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hreal (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (s : ℂ) ∈ closedBall (0 : ℂ) 1 ∩ {w : ℂ | (-1 / 2 : ℝ) ≤ w.re} := by
    refine ⟨?_, ?_⟩
    · simpa only [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
    · change (-1 / 2 : ℝ) ≤ s
      linarith [hs.1]
  have hfc : ContinuousOn (fun s : ℝ => f (s : ℂ)) (Icc (0 : ℝ) 1) :=
    hc.comp Complex.continuous_ofReal.continuousOn hreal
  let G : ℂ → ℂ := fun z => (1 - z) * f z * Q.eval z
  let d : ℝ → ℂ := fun s => ((-1 : ℂ) * f s + (1 - (s : ℂ)) * deriv f s) * Q.eval (s : ℂ) +
    ((1 - (s : ℂ)) * f s) * Q.derivative.eval (s : ℂ)
  have hd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt (fun y : ℝ => G (y : ℂ)) (d s) s := by
    intro s hs
    have hfs : (s : ℂ) ∈ ball (0 : ℂ) 1 := (interval_disc_subset hs
      (mem_closedBall_self (by linarith [hs.2] : 0 ≤ (1 - s) / 2))).1
    have hh := ((((hasDerivAt_const (s : ℂ) (1 : ℂ)).sub (hasDerivAt_id (s : ℂ))).mul
      (hf _ hfs).differentiableAt.hasDerivAt).mul (Q.hasDerivAt (s : ℂ))).comp_ofReal
    simpa only [G, d, zero_sub, Pi.mul_apply, Pi.sub_apply, id_eq] using hh
  have hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖d s‖ ≤ 4 * M * N := by
    intro s hs
    have hscc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    obtain ⟨hfs, hfds⟩ := weighted_deriv_bound hf hM hs
    have hn : ‖(1 : ℂ) - (s : ℂ)‖ = 1 - s := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hscc.2)]
    have hfd : ‖(1 - (s : ℂ)) * deriv f (s : ℂ)‖ ≤ 2 * M := by rwa [norm_mul, hn]
    have hfv : ‖(1 - (s : ℂ)) * f (s : ℂ)‖ ≤ M := by
      rw [norm_mul, hn]
      have hh := mul_le_mul (show 1 - s ≤ 1 by linarith [hs.1]) hfs (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using hh
    dsimp only [d]
    rw [add_mul, neg_one_mul]
    calc
      _ ≤ (‖(-f (s : ℂ)) * Q.eval (s : ℂ)‖ +
        ‖((1 - (s : ℂ)) * deriv f (s : ℂ)) * Q.eval (s : ℂ)‖) +
        ‖((1 - (s : ℂ)) * f (s : ℂ)) * Q.derivative.eval (s : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (M * N + (2 * M) * N) + M * N := by
        simp only [norm_mul, norm_neg] at *
        exact add_le_add (add_le_add
          (mul_le_mul hfs (hN₁ s hscc) (norm_nonneg _) hM0)
          (mul_le_mul hfd (hN₁ s hscc) (norm_nonneg _) (by positivity)))
          (mul_le_mul hfv (hN₂ s hscc) (norm_nonneg _) hM0)
      _ = _ := by ring
  refine ⟨⟨4 * M * N, by positivity⟩, ?_⟩
  apply lipschitzOnWith_of_hasDerivAt_Ico
    (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul hfc).mul hQ.continuousOn) hd
  exact hb

#print axioms exists_lipschitz_weighted_polynomial

end CatalanCore.Uniform.Decay.Machine.RH.Beta
