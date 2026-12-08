module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailXSmooth

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# G3: stable simple roots of a `C¹` equation holomorphic in `y` (moved out of `Period/ParamDiff.lean`)

`stable_root_section`: a continuous simple-root section over a compact parameter set extends to a `C¹` section on an
open neighbourhood. Curve-free.
-/
namespace CatalanCore.Uniform.Decay.Machine

open Filter Topology Set MeasureTheory
open scoped Interval
/-! ## Part A: stable simple roots -/

section StableRoot

/-- Uniqueness of a root in a disc where the derivative stays within a quarter of `a`. -/
theorem root_unique_of_deriv_close {f f' : ℂ → ℂ} {c a : ℂ} {σ : ℝ} (ha : a ≠ 0)
    (hf : ∀ w, HasDerivAt f (f' w) w) (hb : ∀ w ∈ Metric.closedBall c σ, ‖f' w - a‖ ≤ ‖a‖ / 4)
    {y₁ y₂ : ℂ} (h1 : y₁ ∈ Metric.closedBall c σ) (h2 : y₂ ∈ Metric.closedBall c σ)
    (e1 : f y₁ = 0) (e2 : f y₂ = 0) : y₁ = y₂ := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hd : ∀ w : ℂ, HasDerivAt (fun w => f w - a * w) (f' w - a) w :=
    fun w => ((hf w).sub ((hasDerivAt_id' w).const_mul a)).congr_deriv (by ring)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w : ℂ => f w - a * w) (f' := fun w => f' w - a) (s := Metric.closedBall c σ)
    (C := ‖a‖ / 4) (fun w _ => (hd w).hasDerivWithinAt) hb (convex_closedBall c σ) h1 h2
  have e : f y₂ - a * y₂ - (f y₁ - a * y₁) = -(a * (y₂ - y₁)) := by rw [e1, e2]; ring
  have h3 : ‖f y₂ - a * y₂ - (f y₁ - a * y₁)‖ ≤ ‖a‖ / 4 * ‖y₂ - y₁‖ := hmv
  rw [e, norm_neg, norm_mul] at h3
  by_contra hne
  have tpos : 0 < ‖y₂ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  nlinarith [mul_pos hapos tpos]

/-- Existence of a root by the Newton contraction. -/
theorem root_exists_of_newton {f f' : ℂ → ℂ} {c a : ℂ} {ρ : ℝ} (ha : a ≠ 0) (hρ : 0 ≤ ρ)
    (hf : ∀ w, HasDerivAt f (f' w) w) (hb : ∀ w ∈ Metric.closedBall c ρ, ‖f' w - a‖ ≤ ‖a‖ / 4)
    (h0 : ‖f c‖ ≤ 3 / 4 * ρ * ‖a‖) : ∃ y ∈ Metric.closedBall c ρ, f y = 0 := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set g : ℂ → ℂ := fun w => w - f w / a with hg
  have hgd : ∀ w : ℂ, HasDerivAt g (1 - f' w / a) w := fun w =>
    ((hasDerivAt_id' w).sub ((hf w).div_const a))
  have hgb : ∀ w ∈ Metric.closedBall c ρ, ‖1 - f' w / a‖ ≤ 1 / 4 := by
    intro w hw
    have : 1 - f' w / a = -((f' w - a) / a) := by field_simp; ring
    rw [this, norm_neg, norm_div, div_le_iff₀ hapos]
    linarith [hb w hw]
  have hlip : ∀ w₁ ∈ Metric.closedBall c ρ, ∀ w₂ ∈ Metric.closedBall c ρ,
      ‖g w₁ - g w₂‖ ≤ 1 / 4 * ‖w₁ - w₂‖ := by
    intro w₁ h₁ w₂ h₂
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun w => 1 - f' w / a)
      (s := Metric.closedBall c ρ) (C := 1 / 4) (fun w _ => (hgd w).hasDerivWithinAt) hgb
      (convex_closedBall c ρ) h₂ h₁
    exact this
  have hmaps : Set.MapsTo g (Metric.closedBall c ρ) (Metric.closedBall c ρ) := by
    intro w hw
    rw [mem_closedBall_iff_norm] at hw ⊢
    have h1 := hlip w (by rw [mem_closedBall_iff_norm]; exact hw) c (Metric.mem_closedBall_self hρ)
    have h2 : ‖g c - c‖ ≤ 3 / 4 * ρ := by
      have : g c - c = -(f c / a) := by simp [hg]
      rw [this, norm_neg, norm_div, div_le_iff₀ hapos]
      linarith
    calc ‖g w - c‖ = ‖(g w - g c) + (g c - c)‖ := by ring_nf
      _ ≤ ‖g w - g c‖ + ‖g c - c‖ := norm_add_le _ _
      _ ≤ 1 / 4 * ‖w - c‖ + 3 / 4 * ρ := add_le_add h1 h2
      _ ≤ ρ := by linarith
  have hcon : ContractingWith (1 / 4 : NNReal) (hmaps.restrict g _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    simp only [Set.MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    exact hlip p p.2 q q.2
  obtain ⟨y, hy, hfix, -⟩ := hcon.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps
    (x := c) (Metric.mem_closedBall_self hρ) (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have : g y = y := hfix
  have h2 : f y / a = 0 := by simp only [hg] at this; linear_combination -this
  rcases div_eq_zero_iff.1 h2 with h | h
  · exact h
  · exact absurd h ha

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `y`-direction of the real derivative of a map with complex `y`-derivative `Py`. -/
theorem fderiv_inr_apply {Φ Py : E × ℂ → ℂ} (hΦ : ContDiff ℝ 1 Φ)
    (hd : ∀ q : E × ℂ, HasDerivAt (fun y => Φ (q.1, y)) (Py q) q.2) (u : E × ℂ) (w : ℂ) :
    fderiv ℝ Φ u (0, w) = Py u * w := by
  have h1 : HasFDerivAt (fun y : ℂ => Φ (u.1, y)) ((fderiv ℝ Φ u).comp (ContinuousLinearMap.inr ℝ E ℂ))
      u.2 := by
    have := (hΦ.differentiable one_ne_zero u).hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) u.1 u.2)
    exact this
  have h2 : HasFDerivAt (fun y : ℂ => Φ (u.1, y))
      ((ContinuousLinearMap.mul ℝ ℂ (Py u))) u.2 := by
    have := ((hd u).hasFDerivAt.restrictScalars ℝ)
    convert this using 1
    ext w
    simp [mul_comm]
  have := congrArg (fun L => L w) (h1.unique h2)
  simpa using this

variable [ProperSpace E]

theorem stable_root_section (Φ Py : E × ℂ → ℂ) (hΦ : ContDiff ℝ 1 Φ) (hPy : Continuous Py)
    (hd : ∀ q : E × ℂ, HasDerivAt (fun y => Φ (q.1, y)) (Py q) q.2)
    {M : Set E} (hM : IsCompact M) {r : E → ℂ} (hr : ContinuousOn r M)
    (h0 : ∀ p ∈ M, Φ (p, r p) = 0) (hne : ∀ p ∈ M, Py (p, r p) ≠ 0) :
    ∃ (W : Set E) (r' : E → ℂ), IsOpen W ∧ M ⊆ W ∧ (∀ p ∈ M, r' p = r p) ∧
      (∀ p ∈ W, Φ (p, r' p) = 0 ∧ Py (p, r' p) ≠ 0) ∧ ContDiffOn ℝ 1 r' W := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · exact ⟨∅, fun _ => 0, isOpen_empty, subset_rfl, by simp, by simp, contDiffOn_empty⟩
  -- the constants
  have hcpy : ContinuousOn (fun p => ‖Py (p, r p)‖) M :=
    (hPy.comp_continuousOn (continuousOn_id.prodMk hr)).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hM.exists_isMinOn hMne hcpy
  set m : ℝ := ‖Py (p₀, r p₀)‖ with hm
  have hmpos : 0 < m := norm_pos_iff.mpr (hne p₀ hp₀)
  have hmle : ∀ p ∈ M, m ≤ ‖Py (p, r p)‖ := fun p hp => hmin hp
  obtain ⟨C, hC⟩ := hM.exists_bound_of_continuousOn hr
  set T : Set (E × ℂ) := Metric.cthickening 1 M ×ˢ Metric.closedBall (0 : ℂ) (C + 1) with hT
  have hTc : IsCompact T := (hM.cthickening).prod (isCompact_closedBall _ _)
  have hPyu := Metric.uniformContinuousOn_iff.1 (hTc.uniformContinuousOn_of_continuous hPy.continuousOn)
  have hΦu := Metric.uniformContinuousOn_iff.1
    (hTc.uniformContinuousOn_of_continuous hΦ.continuous.continuousOn)
  obtain ⟨η₁, hη₁, hPyη⟩ := hPyu (m / 4) (by positivity)
  set σ : ℝ := min (η₁ / 2) 1 with hσ
  have hσpos : 0 < σ := lt_min (by positivity) one_pos
  have hσ1 : σ ≤ 1 := min_le_right _ _
  have hση : σ ≤ η₁ / 2 := min_le_left _ _
  -- the derivative stays within a quarter of its value at the base point
  have hK1 : ∀ q ∈ M, ∀ p : E, dist p q < σ → ∀ w ∈ Metric.closedBall (r q) σ,
      ‖Py (p, w) - Py (q, r q)‖ < ‖Py (q, r q)‖ / 4 := by
    intro q hq p hpq w hw
    have hT1 : (p, w) ∈ T := by
      refine ⟨Metric.mem_cthickening_of_dist_le p q 1 M hq (by linarith), ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 : ‖w‖ ≤ ‖r q‖ + σ := by
        have := mem_closedBall_iff_norm.1 hw
        calc ‖w‖ = ‖(w - r q) + r q‖ := by ring_nf
          _ ≤ ‖w - r q‖ + ‖r q‖ := norm_add_le _ _
          _ ≤ σ + ‖r q‖ := by linarith
          _ = _ := by ring
      linarith [hC q hq]
    have hT2 : (q, r q) ∈ T := by
      refine ⟨Metric.self_subset_cthickening _ hq, ?_⟩
      rw [mem_closedBall_zero_iff]
      linarith [hC q hq]
    have hdist : dist (p, w) (q, r q) < η₁ := by
      rw [Prod.dist_eq]
      refine max_lt (by linarith) ?_
      have := Metric.mem_closedBall.1 hw
      linarith
    have := hPyη (p, w) hT1 (q, r q) hT2 hdist
    rw [dist_eq_norm] at this
    have := hmle q hq
    linarith
  -- uniqueness
  have huniq : ∀ q ∈ M, ∀ p : E, dist p q < σ → ∀ y₁ ∈ Metric.closedBall (r q) σ,
      ∀ y₂ ∈ Metric.closedBall (r q) σ, Φ (p, y₁) = 0 → Φ (p, y₂) = 0 → y₁ = y₂ := by
    intro q hq p hpq y₁ h1 y₂ h2 e1 e2
    exact root_unique_of_deriv_close (f := fun y => Φ (p, y)) (f' := fun y => Py (p, y))
      (hne q hq) (fun w => hd (p, w)) (fun w hw => (hK1 q hq p hpq w hw).le) h1 h2 e1 e2
  -- Φ is uniformly continuous near the graph
  obtain ⟨η₂, hη₂, hΦη⟩ := hΦu (σ * m / 8) (by positivity)
  -- r is uniformly continuous on M
  obtain ⟨η₃, hη₃, hrη⟩ := Metric.uniformContinuousOn_iff.1
    (hM.uniformContinuousOn_of_continuous hr) (σ / 2) (by positivity)
  set δ : ℝ := min (min σ η₂) (η₃ / 2) with hδ
  have hδpos : 0 < δ := lt_min (lt_min hσpos hη₂) (by positivity)
  have hδσ : δ ≤ σ := (min_le_left _ _).trans (min_le_left _ _)
  have hδη₂ : δ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδη₃ : δ ≤ η₃ / 2 := min_le_right _ _
  -- Newton existence
  have hexist : ∀ q ∈ M, ∀ p : E, dist p q < δ → ∃ y ∈ Metric.closedBall (r q) (σ / 4), Φ (p, y) = 0 := by
    intro q hq p hpq
    have hpq' : dist p q < σ := lt_of_lt_of_le hpq hδσ
    refine root_exists_of_newton (f := fun y => Φ (p, y)) (f' := fun y => Py (p, y))
      (hne q hq) (by positivity) (fun w => hd (p, w)) (fun w hw => ?_) ?_
    · exact (hK1 q hq p hpq' w (Metric.closedBall_subset_closedBall (by linarith) hw)).le
    · have hT1 : (p, r q) ∈ T := by
        refine ⟨Metric.mem_cthickening_of_dist_le p q 1 M hq (by linarith), ?_⟩
        rw [mem_closedBall_zero_iff]; linarith [hC q hq]
      have hT2 : (q, r q) ∈ T := by
        refine ⟨Metric.self_subset_cthickening _ hq, ?_⟩
        rw [mem_closedBall_zero_iff]; linarith [hC q hq]
      have hdist : dist (p, r q) (q, r q) < η₂ := by
        rw [Prod.dist_eq]; refine max_lt (lt_of_lt_of_le hpq hδη₂) ?_; simpa using hη₂
      have := hΦη (p, r q) hT1 (q, r q) hT2 hdist
      rw [dist_eq_norm, h0 q hq, sub_zero] at this
      have := hmle q hq
      show ‖Φ (p, r q)‖ ≤ 3 / 4 * (σ / 4) * ‖Py (q, r q)‖
      nlinarith [mul_le_mul_of_nonneg_left this hσpos.le]
  -- the condition and its uniqueness
  let Cond : E → ℂ → Prop := fun p y =>
    ∃ q ∈ M, dist p q < δ ∧ dist y (r q) < σ / 2 ∧ Φ (p, y) = 0
  have hCuniq : ∀ p y y', Cond p y → Cond p y' → y = y' := by
    rintro p y y' ⟨q, hq, hpq, hy, e⟩ ⟨q', hq', hpq', hy', e'⟩
    have hqq : dist q q' < η₃ := by
      have := dist_triangle_left q q' p
      linarith
    have hrr := hrη q hq q' hq' hqq
    have h1 : y ∈ Metric.closedBall (r q) σ := by
      rw [Metric.mem_closedBall]; linarith
    have h2 : y' ∈ Metric.closedBall (r q) σ := by
      rw [Metric.mem_closedBall]
      have := dist_triangle y' (r q') (r q)
      rw [dist_comm (r q') (r q)] at this
      linarith
    exact huniq q hq p (lt_of_lt_of_le hpq hδσ) y h1 y' h2 e e'
  set W : Set E := {p | ∃ q ∈ M, dist p q < δ} with hW
  have hWopen : IsOpen W := by
    have : W = ⋃ q ∈ M, Metric.ball q δ := by
      ext p; simp [hW, Metric.mem_ball]
    rw [this]; exact isOpen_biUnion fun q _ => Metric.isOpen_ball
  have hMW : M ⊆ W := fun q hq => ⟨q, hq, by simpa using hδpos⟩
  have hWex : ∀ p ∈ W, ∃ y, Cond p y := by
    rintro p ⟨q, hq, hpq⟩
    obtain ⟨y, hy, e⟩ := hexist q hq p hpq
    exact ⟨y, q, hq, hpq, lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith), e⟩
  let r' : E → ℂ := fun p => if h : ∃ y, Cond p y then h.choose else 0
  have hr'c : ∀ p ∈ W, Cond p (r' p) := by
    intro p hp
    have h := hWex p hp
    simp only [r', dif_pos h]
    exact h.choose_spec
  have hr'u : ∀ p y, Cond p y → y = r' p := fun p y hy => by
    have h : ∃ y, Cond p y := ⟨y, hy⟩
    simp only [r', dif_pos h]
    exact hCuniq p y _ hy h.choose_spec
  have hr'M : ∀ p ∈ M, r' p = r p := by
    intro p hp
    exact (hr'u p (r p) ⟨p, hp, by simpa using hδpos, by simpa using (by positivity : (0:ℝ) < σ / 2),
      h0 p hp⟩).symm
  have hPyW : ∀ p ∈ W, Py (p, r' p) ≠ 0 := by
    intro p hp
    obtain ⟨q, hq, hpq, hy, -⟩ := hr'c p hp
    have h1 := hK1 q hq p (lt_of_lt_of_le hpq hδσ) (r' p) (by rw [Metric.mem_closedBall]; linarith)
    intro hz
    rw [hz, zero_sub, norm_neg] at h1
    have := hmle q hq
    linarith
  have hΦW : ∀ p ∈ W, Φ (p, r' p) = 0 := by
    intro p hp
    obtain ⟨q, hq, -, -, e⟩ := hr'c p hp
    exact e
  -- differentiability by the implicit function theorem and local uniqueness
  have hdiff : ∀ p ∈ W, DifferentiableAt ℝ r' p := by
    intro p hp
    obtain ⟨q, hq, hpq, hy, e⟩ := hr'c p hp
    set y₀ := r' p with hy₀
    have hu0 : Φ (p, y₀) = 0 := e
    have hs : HasStrictFDerivAt Φ (fderiv ℝ Φ (p, y₀)) (p, y₀) :=
      hΦ.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
    have hA : (fderiv ℝ Φ (p, y₀)) ∘L ContinuousLinearMap.inr ℝ E ℂ =
        ContinuousLinearMap.mul ℝ ℂ (Py (p, y₀)) :=
      ContinuousLinearMap.ext fun w => by simpa using fderiv_inr_apply hΦ hd (p, y₀) w
    have hinv : (fderiv ℝ Φ (p, y₀) ∘L ContinuousLinearMap.inr ℝ E ℂ).IsInvertible := by
      rw [hA]
      have ha := hPyW p hp
      exact ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.mul ℝ ℂ (Py (p, y₀)))
        (ContinuousLinearMap.mul ℝ ℂ (Py (p, y₀))⁻¹)
        (fun w => by simp only [ContinuousLinearMap.mul_apply']; first | exact inv_mul_cancel_left₀ ha w | exact mul_inv_cancel_left₀ ha w) (fun w => by simp only [ContinuousLinearMap.mul_apply']; first | exact mul_inv_cancel_left₀ ha w | exact inv_mul_cancel_left₀ ha w), rfl⟩
    set ψ := hs.implicitFunctionOfProdDomain hinv with hψ
    have key := hs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
    have htend : Tendsto ψ (𝓝 p) (𝓝 y₀) := hs.tendsto_implicitFunctionOfProdDomain hinv
    have hψd := hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
    have hpair : Tendsto (fun p' => (p', ψ p')) (𝓝 p) (𝓝 (p, y₀)) := tendsto_id.prodMk_nhds htend
    have hev : ∀ᶠ p' in 𝓝 p, r' p' = ψ p' := by
      filter_upwards [hpair.eventually key, hWopen.mem_nhds hp,
        Metric.isOpen_ball.mem_nhds (show p ∈ Metric.ball q δ from hpq),
        htend.eventually (Metric.isOpen_ball.mem_nhds (show y₀ ∈ Metric.ball (r q) (σ / 2) from hy))]
        with p' h1 h2 h3 h4
      have h5 : Φ (p', ψ p') = 0 := by
        have := h1.2 rfl
        rw [this]; exact hu0
      exact (hr'u p' (ψ p') ⟨q, hq, h3, h4, h5⟩).symm
    exact (hψd.congr_of_eventuallyEq (hev.mono fun p' h => h.symm)).differentiableAt
  have hcont : ContinuousOn r' W := fun p hp => (hdiff p hp).continuousAt.continuousWithinAt
  -- the derivative, by implicit differentiation
  have hfd : ∀ p ∈ W, ∀ e : E,
      fderiv ℝ r' p e = -(Py (p, r' p))⁻¹ * fderiv ℝ Φ (p, r' p) (e, 0) := by
    intro p hp e
    have hd' := hdiff p hp
    have hA : HasFDerivAt (fun p' => (p', r' p'))
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ r' p)) p :=
      (hasFDerivAt_id p).prodMk hd'.hasFDerivAt
    have hB : HasFDerivAt (fun p' => Φ (p', r' p'))
        ((fderiv ℝ Φ (p, r' p)).comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ r' p))) p :=
      (hΦ.differentiable one_ne_zero (p, r' p)).hasFDerivAt.comp p hA
    have hC : HasFDerivAt (fun p' => Φ (p', r' p')) (0 : E →L[ℝ] ℂ) p := by
      refine (hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq ?_
      filter_upwards [hWopen.mem_nhds hp] with p' hp'
      exact hΦW p' hp'
    have h1 := congrArg (fun L => L e) (hB.unique hC)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] at h1
    have h2 : (e, fderiv ℝ r' p e) = (e, (0 : ℂ)) + (0, fderiv ℝ r' p e) := by simp
    rw [h2, map_add, fderiv_inr_apply hΦ hd] at h1
    have ha := hPyW p hp
    field_simp
    linear_combination h1
  set D : E → E →L[ℝ] ℂ := fun p =>
    (-(Py (p, r' p))⁻¹) • ((fderiv ℝ Φ (p, r' p)).comp (ContinuousLinearMap.inl ℝ E ℂ)) with hDdef
  have hfd' : ∀ p ∈ W, fderiv ℝ r' p = D p := fun p hp =>
    ContinuousLinearMap.ext fun e => by simp [D, hfd p hp e]
  have hDcont : ContinuousOn D W := by
    have hu : ContinuousOn (fun p => (p, r' p)) W := continuousOn_id.prodMk hcont
    have h1 : ContinuousOn (fun p => fderiv ℝ Φ (p, r' p)) W :=
      (hΦ.continuous_fderiv one_ne_zero).comp_continuousOn hu
    have h2 : ContinuousOn (fun p => (fderiv ℝ Φ (p, r' p)).comp (ContinuousLinearMap.inl ℝ E ℂ)) W :=
      h1.clm_comp continuousOn_const
    have h3 : ContinuousOn (fun p => -(Py (p, r' p))⁻¹) W :=
      ((hPy.comp_continuousOn hu).inv₀ (fun p hp => hPyW p hp)).neg
    exact h3.smul h2
  have hC1 : ContDiffOn ℝ (0 + 1) r' W := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hWopen]
    refine ⟨fun p hp => (hdiff p hp).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact hDcont.congr (fun p hp => hfd' p hp)
  exact ⟨W, r', hWopen, hMW, hr'M, fun p hp => ⟨hΦW p hp, hPyW p hp⟩, by simpa using hC1⟩

end StableRoot

end CatalanCore.Uniform.Decay.Machine
