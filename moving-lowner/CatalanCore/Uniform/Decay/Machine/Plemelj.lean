module

public import CatalanCore.Uniform.Decay.Machine.ArcMorera
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!# Sokhotski-Plemelj on an analytic leg (plemelj-morera, Group F)

Curve-free.  For an `AnalyticLeg` `L` (parametrisation `γ`) and a density `h` holomorphic on `L.W`,
the Cauchy transform of the leg with density `h(t) dt`,
`legTransform L h z = ∫_0^1 h(t) / (z - γ t) dt`, has holomorphic one-sided continuations across the
leg, with jump `-2πi h/γ'`.

Route: no principal values.  In the parameter plane the real segment around `t₀` is shifted, by
Cauchy-Goursat on a rectangle, to the three other sides of a lower (resp. upper) rectangle; the
resulting contour integrals are holomorphic in `z` near `p = γ t₀`.  The difference of the two
continuations is a full rectangle boundary integral, evaluated by the Cauchy formula on a
rectangle (`dslope` and the principal logarithm).
-/
namespace CatalanCore.Uniform.Decay.Machine

open Complex MeasureTheory Metric Set Filter Topology
open scoped Interval Real

/-- Counterclockwise boundary integral of `f` over the rectangle `[a,b] × [c,d]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

/-- Cauchy-Goursat on a rectangle. -/
theorem rectInt_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (H : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[c, d]])) : rectInt f a b c d = 0 := by
  have := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, c⟩ ⟨b, d⟩ (by simpa using H)
  simpa [rectInt, smul_eq_mul] using this

/-- The four side functions are interval integrable. -/
def RectInteg (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b ∧
  IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b ∧
  IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d ∧
  IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d

theorem rectInt_add {f g : ℂ → ℂ} {a b c d : ℝ} (hf : RectInteg f a b c d)
    (hg : RectInteg g a b c d) :
    rectInt (fun t => f t + g t) a b c d = rectInt f a b c d + rectInt g a b c d := by
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨g1, g2, g3, g4⟩ := hg
  unfold rectInt
  rw [intervalIntegral.integral_add f1 g1, intervalIntegral.integral_add f2 g2,
    intervalIntegral.integral_add f3 g3, intervalIntegral.integral_add f4 g4]
  ring

theorem rectInt_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun t => k * f t) a b c d = k * rectInt f a b c d := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem rectInt_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (h1 : ∀ x ∈ [[a, b]], f (x + c * I) = g (x + c * I))
    (h2 : ∀ x ∈ [[a, b]], f (x + d * I) = g (x + d * I))
    (h3 : ∀ y ∈ [[c, d]], f (b + y * I) = g (b + y * I))
    (h4 : ∀ y ∈ [[c, d]], f (a + y * I) = g (a + y * I)) :
    rectInt f a b c d = rectInt g a b c d := by
  unfold rectInt
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_congr h3, intervalIntegral.integral_congr h4]

theorem log_neg_of_im_pos {w : ℂ} (h : 0 < w.im) : Complex.log (-w) = Complex.log w - π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]

theorem log_neg_of_im_neg {w : ℂ} (h : w.im < 0) : Complex.log (-w) = Complex.log w + π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]

theorem ne_zero_of_re_ne {w : ℂ} (h : w.re ≠ 0) : w ≠ 0 := fun h0 => h (by simp [h0])

theorem ne_zero_of_im_ne {w : ℂ} (h : w.im ≠ 0) : w ≠ 0 := fun h0 => h (by simp [h0])

/-- **Cauchy integral formula for a rectangle, kernel `1/(t-τ)`.** -/
theorem rectInt_inv_sub {a b c d : ℝ} {τ : ℂ} (ha : a < τ.re) (hb : τ.re < b) (hc : c < τ.im)
    (hd : τ.im < d) : rectInt (fun t => (t - τ)⁻¹) a b c d = 2 * π * I := by
  have hid : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x => by
    exact (Complex.ofRealCLM.hasDerivAt (x := x))
  have hH : ∀ y : ℝ, y ≠ τ.im → ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) + y * I - τ)) (((x : ℂ) + y * I - τ)⁻¹) x := by
    intro y hy x
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I - τ) 1 x :=
      ((hid x).add_const _).sub_const _
    have h2 : ((x : ℂ) + y * I - τ) ∈ slitPlane := by
      rw [mem_slitPlane_iff]; right; simpa [sub_eq_zero] using hy
    simpa [div_eq_mul_inv] using h1.clog_real h2
  have hVr : ∀ x : ℝ, τ.re < x → ∀ y : ℝ,
      HasDerivAt (fun y : ℝ => Complex.log ((x : ℂ) + y * I - τ)) (I * ((x : ℂ) + y * I - τ)⁻¹) y := by
    intro x hx y
    have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I - τ) I y := by
      simpa using (((hid y).mul_const I).const_add (x : ℂ)).sub_const τ
    have h2 : ((x : ℂ) + y * I - τ) ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left; simpa using hx
    simpa [div_eq_mul_inv] using h1.clog_real h2
  have hVl : ∀ x : ℝ, x < τ.re → ∀ y : ℝ,
      HasDerivAt (fun y : ℝ => Complex.log (τ - x - y * I)) (I * ((x : ℂ) + y * I - τ)⁻¹) y := by
    intro x hx y
    have h1 : HasDerivAt (fun y : ℝ => τ - x - y * I) (-I) y := by
      simpa using ((hid y).mul_const I).const_sub (τ - x)
    have h2 : (τ - x - y * I) ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left; simpa using hx
    have h3 := h1.clog_real h2
    have e : ((x : ℂ) + y * I - τ) = -(τ - x - y * I) := by ring
    rw [e, inv_neg]
    convert h3 using 1
    simp [div_eq_mul_inv]
  have hne1 : ∀ y : ℝ, y ≠ τ.im → ∀ x : ℝ, ((x : ℂ) + y * I - τ) ≠ 0 := by
    intro y hy x
    refine ne_zero_of_im_ne ?_
    simpa [sub_eq_zero] using hy
  have iH : ∀ y : ℝ, y ≠ τ.im →
      ∫ x : ℝ in a..b, ((x : ℂ) + y * I - τ)⁻¹ =
        Complex.log ((b : ℂ) + y * I - τ) - Complex.log ((a : ℂ) + y * I - τ) := by
    intro y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hH y hy x) ?_
    exact (Continuous.inv₀ (by fun_prop) (hne1 y hy)).intervalIntegrable _ _
  have iVr : ∫ y : ℝ in c..d, I * ((b : ℂ) + y * I - τ)⁻¹ =
      Complex.log ((b : ℂ) + d * I - τ) - Complex.log ((b : ℂ) + c * I - τ) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hVr b hb y) ?_
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y => ne_zero_of_re_ne ?_)
    have : ((b : ℂ) + y * I - τ).re = b - τ.re := by simp
    rw [this]; exact (sub_pos.mpr hb).ne'
  have iVl : ∫ y : ℝ in c..d, I * ((a : ℂ) + y * I - τ)⁻¹ =
      Complex.log (τ - a - d * I) - Complex.log (τ - a - c * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hVl a ha y) ?_
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y => ne_zero_of_re_ne ?_)
    have : ((a : ℂ) + y * I - τ).re = a - τ.re := by simp
    rw [this]; exact (sub_neg.mpr ha).ne
  unfold rectInt
  beta_reduce
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    iH c hc.ne, iH d hd.ne', iVr, iVl]
  have e1 : (a : ℂ) + c * I - τ = -(τ - a - c * I) := by ring
  have e2 : (a : ℂ) + d * I - τ = -(τ - a - d * I) := by ring
  have h1 : 0 < (τ - a - c * I).im := by simpa using hc
  have h2 : (τ - a - d * I).im < 0 := by simpa using hd
  rw [e1, e2, log_neg_of_im_pos h1, log_neg_of_im_neg h2]
  ring

theorem RectInteg.of_continuousOn_sides {f : ℂ → ℂ} {a b c d : ℝ}
    (h1 : ContinuousOn (fun x : ℝ => f (x + c * I)) [[a, b]])
    (h2 : ContinuousOn (fun x : ℝ => f (x + d * I)) [[a, b]])
    (h3 : ContinuousOn (fun y : ℝ => f (b + y * I)) [[c, d]])
    (h4 : ContinuousOn (fun y : ℝ => f (a + y * I)) [[c, d]]) : RectInteg f a b c d :=
  ⟨h1.intervalIntegrable, h2.intervalIntegrable, h3.intervalIntegrable, h4.intervalIntegrable⟩

theorem mem_rect_of {a b c d : ℝ} {x y : ℝ} (hx : x ∈ [[a, b]]) (hy : y ∈ [[c, d]]) :
    ((x : ℂ) + y * I) ∈ ([[a, b]] ×ℂ [[c, d]]) :=
  Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simpa using hy⟩

theorem RectInteg.of_continuousOn {f : ℂ → ℂ} {a b c d : ℝ}
    (H : ContinuousOn f ([[a, b]] ×ℂ [[c, d]])) : RectInteg f a b c d := by
  refine RectInteg.of_continuousOn_sides ?_ ?_ ?_ ?_
  · exact H.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (c : ℂ) * I).continuousOn
      (fun x hx => mem_rect_of hx left_mem_uIcc)
  · exact H.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (d : ℂ) * I).continuousOn
      (fun x hx => mem_rect_of hx right_mem_uIcc)
  · exact H.comp (by fun_prop : Continuous fun y : ℝ => (b : ℂ) + (y : ℂ) * I).continuousOn
      (fun y hy => mem_rect_of right_mem_uIcc hy)
  · exact H.comp (by fun_prop : Continuous fun y : ℝ => (a : ℂ) + (y : ℂ) * I).continuousOn
      (fun y hy => mem_rect_of left_mem_uIcc hy)

/-- **Cauchy integral formula on a rectangle.** If `f = ψ(t)/(t-τ)` on the rectangle off `τ`, with
`ψ` holomorphic on an open `U` containing the closed rectangle, and `τ` interior, then the boundary
integral of `f` is `2πi ψ(τ)`. -/
theorem rectInt_pole {a b c d : ℝ} {τ : ℂ} (ha : a < τ.re) (hb : τ.re < b) (hc : c < τ.im)
    (hd : τ.im < d) {U : Set ℂ} (hU : IsOpen U) (hrect : ([[a, b]] ×ℂ [[c, d]]) ⊆ U)
    {ψ f : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ U)
    (hf : ∀ t ∈ ([[a, b]] ×ℂ [[c, d]]), t ≠ τ → f t = ψ t / (t - τ)) :
    rectInt f a b c d = 2 * π * I * ψ τ := by
  have hab : a ≤ b := (ha.trans hb).le
  have hcd : c ≤ d := (hc.trans hd).le
  have hτU : τ ∈ U := by
    refine hrect (Complex.mem_reProdIm.mpr ⟨?_, ?_⟩)
    · rw [uIcc_of_le hab]; exact ⟨ha.le, hb.le⟩
    · rw [uIcc_of_le hcd]; exact ⟨hc.le, hd.le⟩
  have hD : DifferentiableOn ℂ (dslope ψ τ) U := (differentiableOn_dslope (hU.mem_nhds hτU)).mpr hψ
  have hz : rectInt (dslope ψ τ) a b c d = 0 := rectInt_eq_zero (hD.mono hrect)
  have hI : rectInt (fun t => (t - τ)⁻¹) a b c d = 2 * π * I := rectInt_inv_sub ha hb hc hd
  have hint1 : RectInteg (dslope ψ τ) a b c d := RectInteg.of_continuousOn (hD.continuousOn.mono hrect)
  have hint2 : RectInteg (fun t => ψ τ * (t - τ)⁻¹) a b c d := by
    have hre : ∀ x : ℝ, x ∈ ({a, b} : Set ℝ) → x - τ.re ≠ 0 := by
      intro x hx
      rcases hx with rfl | rfl
      · exact (sub_neg.mpr ha).ne
      · exact (sub_pos.mpr hb).ne'
    refine RectInteg.of_continuousOn_sides ?_ ?_ ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ => ne_zero_of_im_ne ?_)
      simpa [sub_eq_zero] using hc.ne
    · refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ => ne_zero_of_im_ne ?_)
      simpa [sub_eq_zero] using hd.ne'
    · refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ => ne_zero_of_re_ne ?_)
      simpa using hre b (by simp)
    · refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x _ => ne_zero_of_re_ne ?_)
      simpa using hre a (by simp)
  have hcongr : rectInt f a b c d =
      rectInt (fun t => dslope ψ τ t + ψ τ * (t - τ)⁻¹) a b c d := by
    have key : ∀ t : ℂ, t ∈ ([[a, b]] ×ℂ [[c, d]]) → t ≠ τ →
        f t = dslope ψ τ t + ψ τ * (t - τ)⁻¹ := by
      intro t ht hne
      rw [hf t ht hne, dslope_of_ne _ hne, slope_def_module]
      have : t - τ ≠ 0 := sub_ne_zero.mpr hne
      simp only [smul_eq_mul]
      field_simp
      ring
    refine rectInt_congr ?_ ?_ ?_ ?_
    · intro x hx
      refine key _ (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩) fun h => ?_
      have := congrArg Complex.im h
      simp at this; exact hc.ne this
    · intro x hx
      refine key _ (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩) fun h => ?_
      have := congrArg Complex.im h
      simp at this; exact hd.ne' this
    · intro y hy
      refine key _ (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩) fun h => ?_
      have := congrArg Complex.re h
      simp at this; exact hb.ne' this
    · intro y hy
      refine key _ (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩) fun h => ?_
      have := congrArg Complex.re h
      simp at this; exact ha.ne this
  rw [hcongr, rectInt_add hint1 hint2, hz, rectInt_const_mul, hI]
  ring

/-- A Cauchy-type integral over a compact parameter interval is holomorphic off the (continuous)
image of the parameter interval. -/
theorem differentiableAt_param {a b : ℝ} {g c : ℝ → ℂ} (hg : ContinuousOn g [[a, b]])
    (hc : ContinuousOn c [[a, b]]) {z₀ : ℂ} (hz : ∀ t ∈ [[a, b]], c t ≠ z₀) :
    DifferentiableAt ℂ (fun z => ∫ t : ℝ in a..b, g t / (z - c t)) z₀ := by
  simp only [div_eq_mul_inv]
  have hK : IsCompact ([[a, b]] : Set ℝ) := isCompact_uIcc
  obtain ⟨t₁, ht₁, hmin⟩ := hK.exists_isMinOn (nonempty_uIcc) (continuousOn_const.sub hc).norm
  set δ := ‖z₀ - c t₁‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz t₁ ht₁).symm)
  have hlow : ∀ t ∈ [[a, b]], δ ≤ ‖z₀ - c t‖ := fun t ht => hmin ht
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hfar : ∀ x ∈ ball z₀ (δ / 2), ∀ t ∈ [[a, b]], δ / 2 ≤ ‖x - c t‖ := by
    intro x hx t ht
    have h1 := hlow t ht
    have h2 : ‖z₀ - x‖ < δ / 2 := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hx
    have h3 : ‖z₀ - c t‖ ≤ ‖z₀ - x‖ + ‖x - c t‖ := by
      calc ‖z₀ - c t‖ = ‖(z₀ - x) + (x - c t)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hne : ∀ x ∈ ball z₀ (δ / 2), ∀ t ∈ [[a, b]], x - c t ≠ 0 := fun x hx t ht h => by
    have := hfar x hx t ht
    rw [h, norm_zero] at this; linarith
  have hcont : ∀ x ∈ ball z₀ (δ / 2), ContinuousOn (fun t => g t * (x - c t)⁻¹) [[a, b]] :=
    fun x hx => hg.mul (ContinuousOn.inv₀ (continuousOn_const.sub hc) (hne x hx))
  have hcont' : ContinuousOn (fun t => g t * (-1 / (z₀ - c t) ^ 2)) [[a, b]] :=
    hg.mul (continuousOn_const.div ((continuousOn_const.sub hc).pow 2)
      (fun t ht => pow_ne_zero 2 (hne z₀ (mem_ball_self hδ2) t ht)))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b)
    (F := fun (x : ℂ) (t : ℝ) => g t * (x - c t)⁻¹)
    (F' := fun (x : ℂ) (t : ℝ) => g t * (-1 / (x - c t) ^ 2)) (x₀ := z₀)
    (s := ball z₀ (δ / 2)) (bound := fun _ => M * ((δ / 2)⁻¹) ^ 2)
    (ball_mem_nhds z₀ hδ2)
    (Filter.mem_of_superset (ball_mem_nhds z₀ hδ2) fun x hx =>
      ((hcont x hx).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hcont z₀ (mem_ball_self hδ2)).intervalIntegrable)
    ((hcont'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ?_ intervalIntegrable_const ?_
  · exact key.2.differentiableAt
  · refine Eventually.of_forall fun t ht x hx => ?_
    have ht' : t ∈ [[a, b]] := uIoc_subset_uIcc ht
    have h := hfar x hx t ht'
    have hpos : 0 < ‖x - c t‖ := lt_of_lt_of_le hδ2 h
    rw [norm_mul, norm_div, norm_neg, norm_one, norm_pow]
    have h1 : ‖g t‖ ≤ M := hM t ht'
    have h2 : 1 / ‖x - c t‖ ^ 2 ≤ ((δ / 2)⁻¹) ^ 2 := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (inv_anti₀ hδ2 h) 2
    exact mul_le_mul h1 h2 (by positivity) ((norm_nonneg _).trans h1)
  · refine Eventually.of_forall fun t ht x hx => ?_
    have ht' : t ∈ [[a, b]] := uIoc_subset_uIcc ht
    have h := (((hasDerivAt_id' x).sub_const (c t)).inv (hne x hx t ht')).const_mul (g t)
    exact h

/-- The Cauchy kernel with density `h` along `γ`, as a function of the parameter-plane point. -/
noncomputable def kern (h γ : ℂ → ℂ) (z : ℂ) : ℂ → ℂ := fun t => h t / (z - γ t)

/-- The Cauchy transform of the leg with density `h(t) dt`. -/
noncomputable def legTransform (L : AnalyticLeg) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, kern h L.γ z (t : ℂ)

/-- Horizontal side integral at height `y`. -/
noncomputable def sideH (h γ : ℂ → ℂ) (a b y : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in a..b, kern h γ z (x + y * I)

/-- Vertical side integral on the line `Re = x₀`. -/
noncomputable def sideV (h γ : ℂ → ℂ) (x₀ y₁ y₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ y : ℝ in y₁..y₂, kern h γ z (x₀ + y * I)

/-- The real segment `[a,b]` moved down to the lower rectangle's other three sides. -/
noncomputable def contLower (h γ : ℂ → ℂ) (a b δ : ℝ) (z : ℂ) : ℂ :=
  sideH h γ a b (-δ) z + I * sideV h γ b (-δ) 0 z - I * sideV h γ a (-δ) 0 z

/-- The real segment `[a,b]` moved up to the upper rectangle's other three sides. -/
noncomputable def contUpper (h γ : ℂ → ℂ) (a b δ : ℝ) (z : ℂ) : ℂ :=
  sideH h γ a b δ z - I * sideV h γ b 0 δ z + I * sideV h γ a 0 δ z

/-- The part of the leg away from the window `[a,b]`. -/
noncomputable def farPart (h γ : ℂ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  (∫ t : ℝ in (0 : ℝ)..a, kern h γ z (t : ℂ)) + ∫ t : ℝ in b..1, kern h γ z (t : ℂ)

theorem contLower_eq_of_rectInt {h γ : ℂ → ℂ} {a b δ : ℝ} {z : ℂ}
    (h0 : rectInt (kern h γ z) a b (-δ) 0 = 0) :
    contLower h γ a b δ z = ∫ x : ℝ in a..b, kern h γ z (x : ℂ) := by
  unfold rectInt at h0
  unfold contLower sideH sideV
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  linear_combination h0

theorem contUpper_eq_of_rectInt {h γ : ℂ → ℂ} {a b δ : ℝ} {z : ℂ}
    (h0 : rectInt (kern h γ z) a b 0 δ = 0) :
    contUpper h γ a b δ z = ∫ x : ℝ in a..b, kern h γ z (x : ℂ) := by
  unfold rectInt at h0
  unfold contUpper sideH sideV
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  linear_combination -h0

theorem contLower_sub_contUpper (h γ : ℂ → ℂ) (a b δ : ℝ) (z : ℂ) :
    contLower h γ a b δ z - contUpper h γ a b δ z =
      rectInt (kern h γ z) a b (-δ) 0 + rectInt (kern h γ z) a b 0 δ := by
  unfold contLower contUpper sideH sideV rectInt
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  ring

theorem rectInt_add_rect {f : ℂ → ℂ} {a b c m d : ℝ}
    (hb1 : IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c m)
    (hb2 : IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume m d)
    (ha1 : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c m)
    (ha2 : IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume m d) :
    rectInt f a b c d = rectInt f a b c m + rectInt f a b m d := by
  unfold rectInt
  rw [← intervalIntegral.integral_add_adjacent_intervals hb1 hb2,
    ← intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
  ring

/-! ### The window around an interior point -/

/-- The closed window rectangle in the parameter plane. -/
abbrev legRect (t₀ r : ℝ) : Set ℂ := [[t₀ - r, t₀ + r]] ×ℂ [[-r, r]]

theorem mem_legRect_of {t₀ r : ℝ} (hr : 0 ≤ r) {x : ℂ} (h1 : t₀ - r ≤ x.re) (h2 : x.re ≤ t₀ + r)
    (h3 : -r ≤ x.im) (h4 : x.im ≤ r) : x ∈ legRect t₀ r := by
  refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
  · rw [uIcc_of_le (by linarith)]; exact ⟨h1, h2⟩
  · rw [uIcc_of_le (by linarith)]; exact ⟨h3, h4⟩

theorem legRect_bounds {t₀ r : ℝ} (hr : 0 ≤ r) {x : ℂ} (hx : x ∈ legRect t₀ r) :
    t₀ - r ≤ x.re ∧ x.re ≤ t₀ + r ∧ -r ≤ x.im ∧ x.im ≤ r := by
  obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.mp hx
  rw [uIcc_of_le (by linarith : t₀ - r ≤ t₀ + r)] at h1
  rw [uIcc_of_le (by linarith : -r ≤ r)] at h2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem zero_mem_uIcc {r : ℝ} (hr : 0 ≤ r) : (0 : ℝ) ∈ [[-r, r]] := by
  rw [uIcc_of_le (by linarith)]; constructor <;> linarith

/-- A window: a small rectangle around `t₀` inside a chart ball, whose image is separated from the
rest of the leg. -/
theorem AnalyticLeg.exists_window (L : AnalyticLeg) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ 0 < t₀ - r ∧ t₀ + r < 1 ∧ ball (t₀ : ℂ) ε ⊆ L.W ∧
      (∀ τ ∈ ball (t₀ : ℂ) ε, deriv L.γ τ ≠ 0) ∧ InjOn L.γ (ball (t₀ : ℂ) ε) ∧
      (∀ x ∈ legRect t₀ r, x ∈ ball (t₀ : ℂ) ε) ∧
      (∀ τ ∈ legRect t₀ r, ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → L.γ (s : ℂ) = L.γ τ → τ = (s : ℂ)) := by
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  obtain ⟨ε, hε, hεW, hder, hinj⟩ := L.chart ht
  obtain ⟨ρ, hρ, hsep⟩ := L.sep ht hε
  have hγc : ContinuousAt L.γ (t₀ : ℂ) :=
    ((L.differentiableOn _ (L.Icc_subset t₀ htI)).differentiableAt
      (L.isOpen_W.mem_nhds (L.Icc_subset t₀ htI))).continuousAt
  obtain ⟨r1, hr1, hball1⟩ := Metric.eventually_nhds_iff_ball.mp
    (hγc.eventually (ball_mem_nhds _ hρ))
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = min (min (min ε r1) t₀) (1 - t₀) := ⟨_, rfl⟩
  have hXpos : 0 < X := by
    rw [hX]; exact lt_min (lt_min (lt_min hε hr1) ht.1) (sub_pos.mpr ht.2)
  have hXε : X ≤ ε := by
    rw [hX]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hXr1 : X ≤ r1 := by
    rw [hX]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hXt : X ≤ t₀ := by
    rw [hX]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hX1 : X ≤ 1 - t₀ := by rw [hX]; exact min_le_right _ _
  have hRc : ∀ x ∈ legRect t₀ (X / 3), ‖x - (t₀ : ℂ)‖ < X := by
    intro x hx
    obtain ⟨b1, b2, b3, b4⟩ := legRect_bounds (by linarith) hx
    have e1 : |(x - (t₀ : ℂ)).re| ≤ X / 3 := by
      rw [abs_le]; simp only [Complex.sub_re, Complex.ofReal_re]
      constructor <;> linarith
    have e2 : |(x - (t₀ : ℂ)).im| ≤ X / 3 := by
      rw [abs_le]; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
      constructor <;> linarith
    have := Complex.norm_le_abs_re_add_abs_im (x - (t₀ : ℂ))
    linarith
  refine ⟨X / 3, ε, by positivity, hε, by linarith, by linarith, hεW, hder, hinj, ?_, ?_⟩
  · intro x hx
    rw [mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le (hRc x hx) hXε
  · intro τ hτ s hs hγ
    have hτ1 : τ ∈ ball (t₀ : ℂ) r1 := by
      rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le (hRc τ hτ) hXr1
    have hτb : τ ∈ ball (t₀ : ℂ) ε := by
      rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le (hRc τ hτ) hXε
    have hlt : ‖L.γ (s : ℂ) - L.γ (t₀ : ℂ)‖ < ρ := by
      rw [hγ]; simpa [dist_eq_norm] using hball1 τ hτ1
    have hs' : |s - t₀| < ε := by
      by_contra hcon
      push Not at hcon
      exact absurd (hsep s hs hcon) (not_le.mpr hlt)
    have hsball : (s : ℂ) ∈ ball (t₀ : ℂ) ε := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hs'
    exact hinj hτb hsball hγ.symm

/-- The hypotheses of one window, bundled. -/
structure Win (L : AnalyticLeg) (h : ℂ → ℂ) (t₀ r ε : ℝ) : Prop where
  hh : DifferentiableOn ℂ h L.W
  hr : 0 < r
  ha : 0 < t₀ - r
  hb : t₀ + r < 1
  ball_W : ball (t₀ : ℂ) ε ⊆ L.W
  der : ∀ τ ∈ ball (t₀ : ℂ) ε, deriv L.γ τ ≠ 0
  inj : InjOn L.γ (ball (t₀ : ℂ) ε)
  rect : ∀ x ∈ legRect t₀ r, x ∈ ball (t₀ : ℂ) ε
  sep : ∀ τ ∈ legRect t₀ r, ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → L.γ (s : ℂ) = L.γ τ → τ = (s : ℂ)

/-- Differentiability in `z` of a side integral, away from the image of the side. -/
theorem diffAt_side (L : AnalyticLeg) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h L.W) {P : ℝ → ℂ}
    {u v : ℝ} {z : ℂ} (hP : Continuous P) (hW : ∀ s ∈ [[u, v]], P s ∈ L.W)
    (hne : ∀ s ∈ [[u, v]], L.γ (P s) ≠ z) :
    DifferentiableAt ℂ (fun z => ∫ s : ℝ in u..v, kern h L.γ z (P s)) z :=
  differentiableAt_param (g := fun s => h (P s)) (c := fun s => L.γ (P s))
    (hh.continuousOn.comp hP.continuousOn hW) (L.continuousOn_γ.comp hP.continuousOn hW) hne

namespace Win

variable {L : AnalyticLeg} {h : ℂ → ℂ} {t₀ r ε : ℝ} (w : Win L h t₀ r ε)
include w

theorem diffAt_h {t : ℂ} (ht : t ∈ ball (t₀ : ℂ) ε) : DifferentiableAt ℂ h t :=
  (w.hh t (w.ball_W ht)).differentiableAt (L.isOpen_W.mem_nhds (w.ball_W ht))

theorem diffAt_γ {t : ℂ} (ht : t ∈ ball (t₀ : ℂ) ε) : DifferentiableAt ℂ L.γ t :=
  (L.differentiableOn t (w.ball_W ht)).differentiableAt (L.isOpen_W.mem_nhds (w.ball_W ht))

theorem γ_ne {t τ : ℂ} (ht : t ∈ ball (t₀ : ℂ) ε) (hτ : τ ∈ ball (t₀ : ℂ) ε) (hne : t ≠ τ) :
    L.γ t ≠ L.γ τ := fun e => hne (w.inj ht hτ e)

theorem kern_diffOn {τ : ℂ} (hτ : τ ∈ ball (t₀ : ℂ) ε) {K : Set ℂ} (hK : K ⊆ ball (t₀ : ℂ) ε)
    (hτK : τ ∉ K) : DifferentiableOn ℂ (kern h L.γ (L.γ τ)) K := by
  intro t ht
  refine DifferentiableAt.differentiableWithinAt ?_
  have htb := hK ht
  have hne : L.γ τ - L.γ t ≠ 0 := by
    refine sub_ne_zero.mpr (w.γ_ne htb hτ ?_).symm
    rintro rfl; exact hτK ht
  exact (w.diffAt_h htb).div ((differentiableAt_const _).sub (w.diffAt_γ htb)) hne

theorem mem_ball_of_V {τ : ℂ} (hτ : τ ∈ legRect t₀ r) : τ ∈ ball (t₀ : ℂ) ε := w.rect τ hτ

/-- The Cauchy formula on the whole window rectangle. -/
theorem rect_pole {τ : ℂ} (h1 : t₀ - r < τ.re) (h2 : τ.re < t₀ + r) (h3 : -r < τ.im)
    (h4 : τ.im < r) :
    rectInt (kern h L.γ (L.γ τ)) (t₀ - r) (t₀ + r) (-r) r =
      -(2 * π * I) * (h τ / deriv L.γ τ) := by
  have hτR : τ ∈ legRect t₀ r := mem_legRect_of w.hr.le h1.le h2.le h3.le h4.le
  have hτb : τ ∈ ball (t₀ : ℂ) ε := w.rect τ hτR
  have hs : DifferentiableOn ℂ (dslope L.γ τ) (ball (t₀ : ℂ) ε) :=
    ((differentiableOn_dslope (L.isOpen_W.mem_nhds (w.ball_W hτb))).mpr
      L.differentiableOn).mono w.ball_W
  have hs0 : ∀ t ∈ ball (t₀ : ℂ) ε, dslope L.γ τ t ≠ 0 := by
    intro t ht
    by_cases hte : t = τ
    · subst hte
      rw [dslope_same]; exact w.der t ht
    · rw [dslope_of_ne _ hte, slope_def_module, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hte))
        (sub_ne_zero.mpr (w.γ_ne ht hτb hte))
  have hψ : DifferentiableOn ℂ (fun t => -h t / dslope L.γ τ t) (ball (t₀ : ℂ) ε) :=
    ((w.hh.mono w.ball_W).neg).div hs hs0
  have key := rectInt_pole (a := t₀ - r) (b := t₀ + r) (c := -r) (d := r) h1 h2 h3 h4
    isOpen_ball (fun x hx => w.rect x hx) hψ (f := kern h L.γ (L.γ τ)) ?_
  · rw [key]
    simp only [dslope_same]
    ring
  · intro t ht hne
    have hne' : t - τ ≠ 0 := sub_ne_zero.mpr hne
    have hd : L.γ t - L.γ τ ≠ 0 := sub_ne_zero.mpr (w.γ_ne (w.rect t ht) hτb hne)
    have hd2 : L.γ τ - L.γ t ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
    simp only [kern, dslope_of_ne _ hne, slope_def_module, smul_eq_mul]
    field_simp
    ring

theorem rect_lower_zero {τ : ℂ} (hτb : τ ∈ ball (t₀ : ℂ) ε) (him : 0 < τ.im) :
    rectInt (kern h L.γ (L.γ τ)) (t₀ - r) (t₀ + r) (-r) 0 = 0 := by
  have hr := w.hr.le
  refine rectInt_eq_zero (w.kern_diffOn hτb ?_ ?_)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Complex.mem_reProdIm.mp hx
    exact w.rect x (Complex.mem_reProdIm.mpr ⟨hx1, uIcc_subset_uIcc_left (zero_mem_uIcc hr) hx2⟩)
  · intro hτ
    have := (Complex.mem_reProdIm.mp hτ).2
    rw [uIcc_of_le (by linarith : -r ≤ 0)] at this
    linarith [this.2]

theorem rect_upper_zero {τ : ℂ} (hτb : τ ∈ ball (t₀ : ℂ) ε) (him : τ.im < 0) :
    rectInt (kern h L.γ (L.γ τ)) (t₀ - r) (t₀ + r) 0 r = 0 := by
  have hr := w.hr.le
  refine rectInt_eq_zero (w.kern_diffOn hτb ?_ ?_)
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Complex.mem_reProdIm.mp hx
    exact w.rect x (Complex.mem_reProdIm.mpr ⟨hx1, uIcc_subset_uIcc_right (zero_mem_uIcc hr) hx2⟩)
  · intro hτ
    have := (Complex.mem_reProdIm.mp hτ).2
    rw [uIcc_of_le hr] at this
    linarith [this.1]

theorem diffAt_sideH {τ : ℂ} (hτ : τ ∈ legRect t₀ r) {y : ℝ} (hy : y ∈ [[-r, r]])
    (hne : y ≠ τ.im) : DifferentiableAt ℂ (sideH h L.γ (t₀ - r) (t₀ + r) y) (L.γ τ) := by
  refine diffAt_side L w.hh (P := fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (by fun_prop) ?_ ?_
  · intro x hx; exact w.ball_W (w.rect _ (mem_rect_of hx hy))
  · intro x hx e
    have := w.inj (w.rect _ (mem_rect_of hx hy)) (w.rect τ hτ) e
    exact hne (by simpa using congrArg Complex.im this)

theorem diffAt_sideV {τ : ℂ} (hτ : τ ∈ legRect t₀ r) {x₀ : ℝ} (hx₀ : x₀ ∈ [[t₀ - r, t₀ + r]])
    (hne : x₀ ≠ τ.re) {y₁ y₂ : ℝ} (hy : [[y₁, y₂]] ⊆ [[-r, r]]) :
    DifferentiableAt ℂ (sideV h L.γ x₀ y₁ y₂) (L.γ τ) := by
  refine diffAt_side L w.hh (P := fun y : ℝ => (x₀ : ℂ) + (y : ℂ) * I) (by fun_prop) ?_ ?_
  · intro y hy'; exact w.ball_W (w.rect _ (mem_rect_of hx₀ (hy hy')))
  · intro y hy' e
    have := w.inj (w.rect _ (mem_rect_of hx₀ (hy hy'))) (w.rect τ hτ) e
    exact hne (by simpa using congrArg Complex.re this)

theorem diffAt_far {τ : ℂ} (hτ : τ ∈ legRect t₀ r) (h1 : t₀ - r < τ.re) (h2 : τ.re < t₀ + r) :
    DifferentiableAt ℂ (farPart h L.γ (t₀ - r) (t₀ + r)) (L.γ τ) := by
  have ha := w.ha
  have hb := w.hb
  have hr := w.hr
  show DifferentiableAt ℂ (fun z => (∫ t : ℝ in (0 : ℝ)..(t₀ - r), kern h L.γ z (t : ℂ)) +
    ∫ t : ℝ in (t₀ + r)..1, kern h L.γ z (t : ℂ)) (L.γ τ)
  refine DifferentiableAt.add ?_ ?_
  · refine diffAt_side L w.hh (P := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal ?_ ?_
    · intro s hs
      rw [uIcc_of_le ha.le] at hs
      exact L.Icc_subset s ⟨hs.1, by linarith [hs.2]⟩
    · intro s hs e
      rw [uIcc_of_le ha.le] at hs
      have := w.sep τ hτ s ⟨hs.1, by linarith [hs.2]⟩ e
      have h3 := congrArg Complex.re this
      simp at h3
      linarith [hs.2]
  · refine diffAt_side L w.hh (P := fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal ?_ ?_
    · intro s hs
      rw [uIcc_of_le hb.le] at hs
      exact L.Icc_subset s ⟨by linarith [hs.1], hs.2⟩
    · intro s hs e
      rw [uIcc_of_le hb.le] at hs
      have := w.sep τ hτ s ⟨by linarith [hs.1], hs.2⟩ e
      have h3 := congrArg Complex.re this
      simp at h3
      linarith [hs.1]

/-- The transform splits as the far part plus the window segment. -/
theorem split {τ : ℂ} (hτ : τ ∈ legRect t₀ r) (h1 : t₀ - r < τ.re) (h2 : τ.re < t₀ + r)
    (him : τ.im ≠ 0) :
    legTransform L h (L.γ τ) = farPart h L.γ (t₀ - r) (t₀ + r) (L.γ τ) +
      ∫ x : ℝ in (t₀ - r)..(t₀ + r), kern h L.γ (L.γ τ) (x : ℂ) := by
  have ha := w.ha
  have hb := w.hb
  have hr := w.hr
  have hc : ContinuousOn (fun s : ℝ => kern h L.γ (L.γ τ) (s : ℂ)) (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.div
      (w.hh.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun s hs => L.Icc_subset s hs))
      (continuousOn_const.sub (L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn
        (fun s hs => L.Icc_subset s hs))) (fun s hs => sub_ne_zero.mpr (fun e => ?_))
    have := w.sep τ hτ s hs e.symm
    exact him (by simpa using congrArg Complex.im this)
  have hI : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      IntervalIntegrable (fun s : ℝ => kern h L.γ (L.γ τ) (s : ℂ)) volume u v := by
    intro u v hu huv hv
    refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv
  unfold legTransform farPart
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (t₀ - r) le_rfl (by linarith)
      (by linarith)) (hI (t₀ - r) 1 (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hI (t₀ - r) (t₀ + r) (by linarith)
      (by linarith) (by linarith)) (hI (t₀ + r) 1 (by linarith) (by linarith) le_rfl)]
  ring

theorem side_integrable {τ : ℂ} (hτ : τ ∈ legRect t₀ r) {x₀ : ℝ} (hx₀ : x₀ ∈ [[t₀ - r, t₀ + r]])
    (hne : x₀ ≠ τ.re) :
    IntervalIntegrable (fun y : ℝ => kern h L.γ (L.γ τ) ((x₀ : ℂ) + y * I)) volume (-r) r := by
  have hr := w.hr.le
  have hcont := (w.kern_diffOn (w.rect τ hτ) (K := legRect t₀ r \ {τ})
    (fun x hx => w.rect x hx.1) (fun h => h.2 rfl)).continuousOn
  refine ContinuousOn.intervalIntegrable ?_
  refine hcont.comp (by fun_prop : Continuous fun y : ℝ => (x₀ : ℂ) + (y : ℂ) * I).continuousOn ?_
  intro y hy
  refine ⟨Complex.mem_reProdIm.mpr ⟨by simpa using hx₀, by simpa using hy⟩, ?_⟩
  intro hmem
  have : ((x₀ : ℂ) + (y : ℂ) * I) = τ := hmem
  exact hne (by simpa using congrArg Complex.re this)

end Win

/-- **Sokhotski-Plemelj on an analytic leg.** -/
theorem plemelj (L : AnalyticLeg) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h L.W) {t₀ : ℝ}
    (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (V : Set ℂ) (Tp Tm : ℂ → ℂ), IsOpen V ∧ (t₀ : ℂ) ∈ V ∧ V ⊆ L.W ∧ InjOn L.γ V ∧
      (∀ τ ∈ V, deriv L.γ τ ≠ 0) ∧ IsOpen (L.γ '' V) ∧
      DifferentiableOn ℂ Tp (L.γ '' V) ∧ DifferentiableOn ℂ Tm (L.γ '' V) ∧
      (∀ τ ∈ V, 0 < τ.im → legTransform L h (L.γ τ) = Tp (L.γ τ)) ∧
      (∀ τ ∈ V, τ.im < 0 → legTransform L h (L.γ τ) = Tm (L.γ τ)) ∧
      (∀ τ ∈ V, Tp (L.γ τ) - Tm (L.γ τ) = -(2 * π * I) * (h τ / deriv L.γ τ)) ∧
      (∀ τ ∈ V, L.γ τ ∈ L.arc ↔ τ.im = 0) := by
  obtain ⟨r, ε, hr, hε, ha, hb, hεW, hder, hinj, hrect, hsep⟩ := L.exists_window ht
  have w : Win L h t₀ r ε := ⟨hh, hr, ha, hb, hεW, hder, hinj, hrect, hsep⟩
  set V : Set ℂ := {τ | t₀ - r < τ.re ∧ τ.re < t₀ + r ∧ -r < τ.im ∧ τ.im < r} with hV
  have hVR : ∀ τ ∈ V, τ ∈ legRect t₀ r := fun τ hτ =>
    mem_legRect_of hr.le hτ.1.le hτ.2.1.le hτ.2.2.1.le hτ.2.2.2.le
  have hVb : ∀ τ ∈ V, τ ∈ ball (t₀ : ℂ) ε := fun τ hτ => hrect τ (hVR τ hτ)
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hneH : ∀ y : ℝ, y ∈ [[-r, r]] → ∀ τ ∈ V, y = -r ∨ y = r → y ≠ τ.im := by
    intro y _ τ hτ hy hyi
    rcases hy with rfl | rfl
    · linarith [hτ.2.2.1]
    · linarith [hτ.2.2.2]
  have hrr := hr.le
  have hsub1 : [[-r, (0 : ℝ)]] ⊆ [[-r, r]] := uIcc_subset_uIcc_left (zero_mem_uIcc hrr)
  have hsub2 : [[(0 : ℝ), r]] ⊆ [[-r, r]] := uIcc_subset_uIcc_right (zero_mem_uIcc hrr)
  have hmr : (-r) ∈ [[-r, r]] := left_mem_uIcc
  have hpr : r ∈ [[-r, r]] := right_mem_uIcc
  have hma : (t₀ - r) ∈ [[t₀ - r, t₀ + r]] := left_mem_uIcc
  have hmb : (t₀ + r) ∈ [[t₀ - r, t₀ + r]] := right_mem_uIcc
  have hdiffP : ∀ τ ∈ V, DifferentiableAt ℂ
      (fun z => farPart h L.γ (t₀ - r) (t₀ + r) z + contLower h L.γ (t₀ - r) (t₀ + r) r z)
      (L.γ τ) := by
    intro τ hτ
    have hτR := hVR τ hτ
    refine (w.diffAt_far hτR hτ.1 hτ.2.1).add ?_
    show DifferentiableAt ℂ (fun z => sideH h L.γ (t₀ - r) (t₀ + r) (-r) z +
      I * sideV h L.γ (t₀ + r) (-r) 0 z - I * sideV h L.γ (t₀ - r) (-r) 0 z) (L.γ τ)
    refine DifferentiableAt.sub (DifferentiableAt.add ?_ ?_) ?_
    · exact w.diffAt_sideH hτR hmr (hneH _ hmr τ hτ (Or.inl rfl))
    · exact (w.diffAt_sideV hτR hmb hτ.2.1.ne' hsub1).const_mul I
    · exact (w.diffAt_sideV hτR hma hτ.1.ne hsub1).const_mul I
  have hdiffM : ∀ τ ∈ V, DifferentiableAt ℂ
      (fun z => farPart h L.γ (t₀ - r) (t₀ + r) z + contUpper h L.γ (t₀ - r) (t₀ + r) r z)
      (L.γ τ) := by
    intro τ hτ
    have hτR := hVR τ hτ
    refine (w.diffAt_far hτR hτ.1 hτ.2.1).add ?_
    show DifferentiableAt ℂ (fun z => sideH h L.γ (t₀ - r) (t₀ + r) r z -
      I * sideV h L.γ (t₀ + r) 0 r z + I * sideV h L.γ (t₀ - r) 0 r z) (L.γ τ)
    refine DifferentiableAt.add (DifferentiableAt.sub ?_ ?_) ?_
    · exact w.diffAt_sideH hτR hpr (hneH _ hpr τ hτ (Or.inr rfl))
    · exact (w.diffAt_sideV hτR hmb hτ.2.1.ne' hsub2).const_mul I
    · exact (w.diffAt_sideV hτR hma hτ.1.ne hsub2).const_mul I
  refine ⟨V, fun z => farPart h L.γ (t₀ - r) (t₀ + r) z + contLower h L.γ (t₀ - r) (t₀ + r) r z,
    fun z => farPart h L.γ (t₀ - r) (t₀ + r) z + contUpper h L.γ (t₀ - r) (t₀ + r) r z,
    hVo, ?_, fun τ hτ => w.ball_W (hVb τ hτ), hinj.mono (fun τ hτ => hVb τ hτ),
    fun τ hτ => hder τ (hVb τ hτ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hV, mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨τ, hτ, rfl⟩
    have hs : HasStrictDerivAt L.γ (deriv L.γ τ) τ :=
      (L.analyticOnNhd τ (w.ball_W (hVb τ hτ))).hasStrictDerivAt
    rw [← hs.map_nhds_eq (hder τ (hVb τ hτ))]
    exact image_mem_map (hVo.mem_nhds hτ)
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (hdiffP τ hτ).differentiableWithinAt
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (hdiffM τ hτ).differentiableWithinAt
  · intro τ hτ him
    show _ = farPart h L.γ (t₀ - r) (t₀ + r) (L.γ τ) + contLower h L.γ (t₀ - r) (t₀ + r) r (L.γ τ)
    rw [w.split (hVR τ hτ) hτ.1 hτ.2.1 him.ne',
      contLower_eq_of_rectInt (w.rect_lower_zero (hVb τ hτ) him)]
  · intro τ hτ him
    show _ = farPart h L.γ (t₀ - r) (t₀ + r) (L.γ τ) + contUpper h L.γ (t₀ - r) (t₀ + r) r (L.γ τ)
    rw [w.split (hVR τ hτ) hτ.1 hτ.2.1 him.ne,
      contUpper_eq_of_rectInt (w.rect_upper_zero (hVb τ hτ) him)]
  · intro τ hτ
    have hτR := hVR τ hτ
    show (farPart h L.γ (t₀ - r) (t₀ + r) (L.γ τ) + contLower h L.γ (t₀ - r) (t₀ + r) r (L.γ τ)) -
      (farPart h L.γ (t₀ - r) (t₀ + r) (L.γ τ) + contUpper h L.γ (t₀ - r) (t₀ + r) r (L.γ τ)) = _
    have hsplit : rectInt (kern h L.γ (L.γ τ)) (t₀ - r) (t₀ + r) (-r) r =
        rectInt (kern h L.γ (L.γ τ)) (t₀ - r) (t₀ + r) (-r) 0 +
          rectInt (kern h L.γ (L.γ τ)) (t₀ - r) (t₀ + r) 0 r := by
      refine rectInt_add_rect ?_ ?_ ?_ ?_
      · exact (w.side_integrable hτR hmb hτ.2.1.ne').mono_set hsub1
      · exact (w.side_integrable hτR hmb hτ.2.1.ne').mono_set hsub2
      · exact (w.side_integrable hτR hma hτ.1.ne).mono_set hsub1
      · exact (w.side_integrable hτR hma hτ.1.ne).mono_set hsub2
    rw [← w.rect_pole hτ.1 hτ.2.1 hτ.2.2.1 hτ.2.2.2, hsplit, ← contLower_sub_contUpper]
    ring
  · intro τ hτ
    constructor
    · rintro ⟨s, hs, e⟩
      have := hsep τ (hVR τ hτ) s (Ioo_subset_Icc_self hs) e
      simpa using congrArg Complex.im this
    · intro him
      have hτs : τ = ((τ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
      refine ⟨τ.re, ⟨by linarith [hτ.1], by linarith [hτ.2.1]⟩, ?_⟩
      show L.γ ((τ.re : ℝ) : ℂ) = L.γ τ
      rw [← hτs]

/-- **Orientation.** The "upper" side `Im τ > 0` of the parameter plane is the left side of the
oriented leg: the curve `s ↦ γ(t₀ + i s)` has velocity `i γ'(t₀)` at `s = 0`. -/
theorem plemelj_orientation (L : AnalyticLeg) {t₀ : ℝ} (ht : t₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => L.γ ((t₀ : ℂ) + (s : ℂ) * I)) (I * deriv L.γ (t₀ : ℂ)) 0 := by
  have hγ : HasDerivAt L.γ (deriv L.γ (t₀ : ℂ)) ((t₀ : ℂ) + ((0 : ℝ) : ℂ) * I) := by
    simpa using (L.hasStrictDerivAt ht).hasDerivAt
  have hin : HasDerivAt (fun s : ℝ => (t₀ : ℂ) + (s : ℂ) * I) I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add (t₀ : ℂ)
  have := hγ.scomp_of_eq (0 : ℝ) hin (by simp)
  exact (by simpa [mul_comm] using this : HasDerivAt (L.γ ∘ fun s : ℝ => (t₀ : ℂ) + (s : ℂ) * I)
    (I * deriv L.γ (t₀ : ℂ)) 0)

/-- **One-sided boundary values.** At every point of the window the transform has the limit `Tp z₀`
from the left side and `Tm z₀` from the right side. -/
theorem plemelj_boundary (L : AnalyticLeg) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h L.W) {t₀ : ℝ}
    (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ (V : Set ℂ) (Tp Tm : ℂ → ℂ), IsOpen V ∧ (t₀ : ℂ) ∈ V ∧
      (∀ τ ∈ V, Tendsto (legTransform L h) (𝓝[L.γ '' (V ∩ {σ | 0 < σ.im})] (L.γ τ))
        (𝓝 (Tp (L.γ τ)))) ∧
      (∀ τ ∈ V, Tendsto (legTransform L h) (𝓝[L.γ '' (V ∩ {σ | σ.im < 0})] (L.γ τ))
        (𝓝 (Tm (L.γ τ)))) ∧
      (∀ τ ∈ V, Tp (L.γ τ) - Tm (L.γ τ) = -(2 * π * I) * (h τ / deriv L.γ τ)) := by
  obtain ⟨V, Tp, Tm, hVo, ht0, hVW, hinj, hder, hopen, hdp, hdm, hp, hm, hj, -⟩ := plemelj L hh ht
  refine ⟨V, Tp, Tm, hVo, ht0, ?_, ?_, hj⟩
  · intro τ hτ
    have hc : ContinuousAt Tp (L.γ τ) :=
      (hdp _ ⟨τ, hτ, rfl⟩).continuousWithinAt.continuousAt (hopen.mem_nhds ⟨τ, hτ, rfl⟩)
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨σ, ⟨hσ, hσi⟩, rfl⟩ := hz
    exact (hp σ hσ hσi).symm
  · intro τ hτ
    have hc : ContinuousAt Tm (L.γ τ) :=
      (hdm _ ⟨τ, hτ, rfl⟩).continuousWithinAt.continuousAt (hopen.mem_nhds ⟨τ, hτ, rfl⟩)
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨σ, ⟨hσ, hσi⟩, rfl⟩ := hz
    exact (hm σ hσ hσi).symm

#print axioms plemelj
#print axioms plemelj_orientation
#print axioms plemelj_boundary

end CatalanCore.Uniform.Decay.Machine
