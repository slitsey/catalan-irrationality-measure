module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-!# Arc-Morera removability (plemelj-morera, Group F)

Curve-free.  A function `G`, continuous on an open set `U` and holomorphic on `U` minus the open arc
`γ((0,1))` of an analytic leg, is holomorphic on `U`.

* `differentiableOn_of_continuousOn_off_real`: Morera across the real axis (rectangles through
  `integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`, then
  `isConservativeOn_and_continuousOn_iff_isDifferentiableOn`).
* `AnalyticLeg`: the leg data (an analytic parametrisation with nonzero derivative, injective on
  `[0,1]`), the local chart `AnalyticLeg.chart`, the separation lemma `AnalyticLeg.sep`.
* `AnalyticLeg.differentiableAt_arc`: removability at an interior point, by straightening the leg
  with the local inverse of `γ`.
* `AnalyticLeg.differentiableOn_of_arc`: the full statement, endpoints included (isolated points,
  `analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open Complex MeasureTheory Metric Set Filter Topology
open scoped Interval

/-- Rectangle boundary integral of a function continuous on `U` and holomorphic on `U` off the real
axis vanishes when the rectangle does not cross the axis. -/
theorem rect_boundary_eq_zero_of_noaxis {U : Set ℂ} {H : ℂ → ℂ} (hc : ContinuousOn H U)
    (hd : DifferentiableOn ℂ H (U \ {z : ℂ | z.im = 0})) (z w : ℂ)
    (hzw : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ U)
    (h0 : (0 : ℝ) ∉ Ioo (min z.im w.im) (max z.im w.im)) :
    (∫ x : ℝ in z.re..w.re, H (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, H (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, H (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, H (z.re + y * I)) = 0 := by
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H z w (hc.mono hzw)
    (hd.mono ?_)
  intro x hx
  have hx' := Complex.mem_reProdIm.mp hx
  have hxm : x ∈ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    Complex.mem_reProdIm.mpr ⟨Ioo_subset_Icc_self hx'.1, Ioo_subset_Icc_self hx'.2⟩
  refine ⟨hzw hxm, fun h => h0 ?_⟩
  have : x.im = 0 := h
  exact this ▸ hx'.2

/-- Rectangle boundary integral of a function continuous on `U` and holomorphic off the real axis. -/
theorem rect_boundary_eq_zero_off_real {U : Set ℂ} {H : ℂ → ℂ} (hc : ContinuousOn H U)
    (hd : DifferentiableOn ℂ H (U \ {z : ℂ | z.im = 0})) (z w : ℂ)
    (hzw : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ U) :
    (∫ x : ℝ in z.re..w.re, H (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, H (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, H (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, H (z.re + y * I)) = 0 := by
  by_cases h0 : (0 : ℝ) ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have hz0 : (0 : ℝ) ∈ [[z.im, w.im]] := Ioo_subset_Icc_self h0
    have hzre : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
    have hwre : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
    have hs1 : ([[z.re, ((w.re : ℝ) : ℂ).re]] ×ℂ [[z.im, ((w.re : ℝ) : ℂ).im]]) ⊆ U := by
      refine Subset.trans ?_ hzw
      intro x hx
      have hx' := Complex.mem_reProdIm.mp hx
      refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
      · simpa using hx'.1
      · have : x.im ∈ [[z.im, 0]] := by simpa using hx'.2
        exact uIcc_subset_uIcc_left hz0 this
    have hs2 : ([[((z.re : ℝ) : ℂ).re, w.re]] ×ℂ [[((z.re : ℝ) : ℂ).im, w.im]]) ⊆ U := by
      refine Subset.trans ?_ hzw
      intro x hx
      have hx' := Complex.mem_reProdIm.mp hx
      refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
      · simpa using hx'.1
      · have : x.im ∈ [[0, w.im]] := by simpa using hx'.2
        exact uIcc_subset_uIcc_right hz0 this
    have hn1 : (0 : ℝ) ∉ Ioo (min z.im ((w.re : ℝ) : ℂ).im) (max z.im ((w.re : ℝ) : ℂ).im) := by
      rintro ⟨h1, h2⟩
      simp only [Complex.ofReal_im] at h1 h2
      rcases le_total z.im 0 with h | h
      · rw [max_eq_right h] at h2; exact lt_irrefl _ h2
      · rw [min_eq_right h] at h1; exact lt_irrefl _ h1
    have hn2 : (0 : ℝ) ∉ Ioo (min ((z.re : ℝ) : ℂ).im w.im) (max ((z.re : ℝ) : ℂ).im w.im) := by
      rintro ⟨h1, h2⟩
      simp only [Complex.ofReal_im] at h1 h2
      rcases le_total w.im 0 with h | h
      · rw [max_eq_left h] at h2; exact lt_irrefl _ h2
      · rw [min_eq_left h] at h1; exact lt_irrefl _ h1
    have h1 := rect_boundary_eq_zero_of_noaxis hc hd z ((w.re : ℝ) : ℂ) hs1 hn1
    have h2 := rect_boundary_eq_zero_of_noaxis hc hd ((z.re : ℝ) : ℂ) w hs2 hn2
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, add_zero] at h1 h2
    have hcont : ∀ a : ℝ, a ∈ [[z.re, w.re]] →
        ContinuousOn (fun y : ℝ => H ((a : ℂ) + y * I)) [[z.im, w.im]] := by
      intro a ha
      refine hc.comp (by fun_prop : Continuous fun y : ℝ => (a : ℂ) + y * I).continuousOn ?_
      intro y hy
      exact hzw (Complex.mem_reProdIm.mpr ⟨by simpa using ha, by simpa using hy⟩)
    have hI : ∀ a : ℝ, a ∈ [[z.re, w.re]] →
        IntervalIntegrable (fun y : ℝ => H ((a : ℂ) + y * I)) volume z.im w.im :=
      fun a ha => (hcont a ha).intervalIntegrable
    have hsplit : ∀ a : ℝ, a ∈ [[z.re, w.re]] →
        (∫ y : ℝ in z.im..w.im, H ((a : ℂ) + y * I)) =
          (∫ y : ℝ in z.im..0, H ((a : ℂ) + y * I)) + ∫ y : ℝ in (0 : ℝ)..w.im, H ((a : ℂ) + y * I) := by
      intro a ha
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hI a ha).mono_set (uIcc_subset_uIcc_left hz0))
        ((hI a ha).mono_set (uIcc_subset_uIcc_right hz0))).symm
    rw [hsplit w.re hwre, hsplit z.re hzre]
    simp only [smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2
  · exact rect_boundary_eq_zero_of_noaxis hc hd z w hzw h0

/-- **Morera across the real axis.** -/
theorem differentiableOn_of_continuousOn_off_real {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ}
    (hc : ContinuousOn H U) (hd : DifferentiableOn ℂ H (U \ {z : ℂ | z.im = 0})) :
    DifferentiableOn ℂ H U := by
  rw [← isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU]
  refine ⟨?_, hc⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  exact rect_boundary_eq_zero_off_real hc hd z w hzw

/-- **Analytic leg data.** `γ` is holomorphic on an open `W ⊇ [0,1]`, has nonzero derivative on
the open interval `(0,1)` (at an end it may vanish: an end-chart leg `z - a = τ^e` has `γ'(0) = 0`),
and is injective on `[0,1]`. -/
structure AnalyticLeg where
  γ : ℂ → ℂ
  W : Set ℂ
  isOpen_W : IsOpen W
  Icc_subset : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (t : ℂ) ∈ W
  differentiableOn : DifferentiableOn ℂ γ W
  deriv_ne_zero : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → deriv γ (t : ℂ) ≠ 0
  injOn : InjOn (fun t : ℝ => γ (t : ℂ)) (Icc (0 : ℝ) 1)

namespace AnalyticLeg

variable (L : AnalyticLeg)

/-- The closed leg `γ([0,1])`. -/
def range : Set ℂ := (fun t : ℝ => L.γ (t : ℂ)) '' Icc (0 : ℝ) 1

/-- The open arc `γ((0,1))`. -/
def arc : Set ℂ := (fun t : ℝ => L.γ (t : ℂ)) '' Ioo (0 : ℝ) 1

theorem arc_subset_range : L.arc ⊆ L.range := image_mono Ioo_subset_Icc_self

theorem continuousOn_γ : ContinuousOn L.γ L.W := L.differentiableOn.continuousOn

theorem isCompact_range : IsCompact L.range :=
  isCompact_Icc.image_of_continuousOn
    (L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn
      (fun t ht => L.Icc_subset t ht))

theorem analyticOnNhd : AnalyticOnNhd ℂ L.γ L.W :=
  L.differentiableOn.analyticOnNhd L.isOpen_W

theorem hasStrictDerivAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasStrictDerivAt L.γ (deriv L.γ (t : ℂ)) (t : ℂ) :=
  (L.analyticOnNhd _ (L.Icc_subset t ht)).hasStrictDerivAt

theorem continuousAt_deriv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (deriv L.γ) (t : ℂ) :=
  ((L.analyticOnNhd.deriv) _ (L.Icc_subset t ht)).continuousAt

/-- Local chart at an interior point of the leg: a ball in the parameter plane inside `W`, where `γ` is
injective with nonzero derivative. -/
theorem chart {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ball (t₀ : ℂ) ε ⊆ L.W ∧ (∀ τ ∈ ball (t₀ : ℂ) ε, deriv L.γ τ ≠ 0) ∧
      InjOn L.γ (ball (t₀ : ℂ) ε) := by
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hs := L.hasStrictDerivAt htI
  have hne := L.deriv_ne_zero t₀ ht
  have h1 : ∀ᶠ τ in 𝓝 (t₀ : ℂ), τ ∈ L.W := L.isOpen_W.mem_nhds (L.Icc_subset t₀ htI)
  have h2 : ∀ᶠ τ in 𝓝 (t₀ : ℂ), deriv L.γ τ ≠ 0 := (L.continuousAt_deriv htI).eventually_ne hne
  have h3 := hs.eventually_left_inverse hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (h2.and h3))
  refine ⟨ε, hε, fun τ hτ => (hball τ hτ).1, fun τ hτ => (hball τ hτ).2.1, ?_⟩
  intro a ha b hb hab
  have := (hball a ha).2.2
  have h' := (hball b hb).2.2
  rw [← this, ← h', hab]

/-- Separation: points of the leg away from `t₀` stay away from `γ t₀`. -/
theorem sep {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → ε ≤ |s - t₀| → ρ ≤ ‖L.γ (s : ℂ) - L.γ (t₀ : ℂ)‖ := by
  set K : Set ℝ := Icc (0 : ℝ) 1 ∩ {s | ε ≤ |s - t₀|} with hK
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn (fun s : ℝ => ‖L.γ (s : ℂ) - L.γ (t₀ : ℂ)‖) (Icc (0 : ℝ) 1) :=
    (((L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn
      (fun t ht => L.Icc_subset t ht)).sub continuousOn_const)).norm
  by_cases hne : K.Nonempty
  · obtain ⟨s₀, hs₀, hmin⟩ := hKc.exists_isMinOn hne (hcont.mono inter_subset_left)
    refine ⟨‖L.γ (s₀ : ℂ) - L.γ (t₀ : ℂ)‖, ?_, fun s hs hse => hmin ⟨hs, hse⟩⟩
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    intro h
    have := L.injOn hs₀.1 (Ioo_subset_Icc_self ht) h
    have h2 := hs₀.2
    simp only [mem_ofPred_eq, this, sub_self, abs_zero] at h2
    linarith
  · refine ⟨1, one_pos, fun s hs hse => absurd ⟨s, hs, hse⟩ hne⟩

/-- **Arc-Morera at an interior point of the leg.** -/
theorem differentiableAt_arc {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} (hc : ContinuousOn G U)
    (hd : DifferentiableOn ℂ G (U \ L.arc)) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1)
    (hp : L.γ (t₀ : ℂ) ∈ U) : DifferentiableAt ℂ G (L.γ (t₀ : ℂ)) := by
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  obtain ⟨ε, hε, hεW, hder, hinj⟩ := L.chart ht
  obtain ⟨ρ, hρ, hsep⟩ := L.sep ht hε
  have hγc : ContinuousAt L.γ (t₀ : ℂ) :=
    ((L.differentiableOn _ (L.Icc_subset t₀ htI)).differentiableAt
      (L.isOpen_W.mem_nhds (L.Icc_subset t₀ htI))).continuousAt
  have hev : ∀ᶠ τ in 𝓝 (t₀ : ℂ), L.γ τ ∈ ball (L.γ (t₀ : ℂ)) ρ ∩ U :=
    hγc.eventually ((isOpen_ball.inter hU).mem_nhds ⟨mem_ball_self hρ, hp⟩)
  have hεev : ∀ᶠ τ in 𝓝 (t₀ : ℂ), τ ∈ ball (t₀ : ℂ) ε := ball_mem_nhds _ hε
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff_ball.mp (hεev.and hev)
  obtain ⟨H, hHdef⟩ : ∃ H : ℂ → ℂ, ∀ τ, H τ = G (L.γ τ) := ⟨_, fun _ => rfl⟩
  have key : ∀ τ ∈ ball (t₀ : ℂ) ε', ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → L.γ τ = L.γ (s : ℂ) →
      τ = (s : ℂ) := by
    intro τ hτ s hs hts
    have hτ' := hball' τ hτ
    have hlt : ‖L.γ (s : ℂ) - L.γ (t₀ : ℂ)‖ < ρ := by
      rw [← hts]
      simpa [dist_eq_norm] using hτ'.2.1
    have hs' : |s - t₀| < ε := by
      by_contra hcon
      push Not at hcon
      exact absurd (hsep s hs hcon) (not_le.mpr hlt)
    have hsball : (s : ℂ) ∈ ball (t₀ : ℂ) ε := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hs'
    exact hinj hτ'.1 hsball hts
  have hHc : ContinuousOn H (ball (t₀ : ℂ) ε') := by
    have : ContinuousOn (fun τ => G (L.γ τ)) (ball (t₀ : ℂ) ε') :=
      hc.comp (L.continuousOn_γ.mono (fun τ hτ => hεW (hball' τ hτ).1))
        (fun τ hτ => (hball' τ hτ).2.2)
    exact this.congr (fun τ _ => hHdef τ)
  have hHd : DifferentiableOn ℂ H (ball (t₀ : ℂ) ε' \ {z : ℂ | z.im = 0}) := by
    intro τ hτ
    have hτb := hτ.1
    have hnot : L.γ τ ∉ L.range := by
      rintro ⟨s, hs, hts⟩
      have := key τ hτb s hs hts.symm
      apply hτ.2
      show τ.im = 0
      rw [this]; simp
    have hGd : DifferentiableAt ℂ G (L.γ τ) := by
      refine hd.differentiableAt (Filter.mem_of_superset
        ((hU.inter L.isCompact_range.isClosed.isOpen_compl).mem_nhds
          ⟨(hball' τ hτb).2.2, hnot⟩) ?_)
      exact fun w hw => ⟨hw.1, fun h => hw.2 (L.arc_subset_range h)⟩
    have hW : τ ∈ L.W := hεW (hball' τ hτb).1
    have hγd : DifferentiableAt ℂ L.γ τ :=
      (L.differentiableOn τ hW).differentiableAt (L.isOpen_W.mem_nhds hW)
    have := hGd.comp τ hγd
    refine (this.differentiableWithinAt).congr (fun x hx => ?_) (hHdef τ)
    exact hHdef x
  have hH := differentiableOn_of_continuousOn_off_real isOpen_ball hHc hHd
  have hHt : DifferentiableAt ℂ H (t₀ : ℂ) :=
    (hH _ (mem_ball_self hε')).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε'))
  have hs := L.hasStrictDerivAt htI
  have hne := L.deriv_ne_zero t₀ ht
  have hR := hs.eventually_right_inverse hne
  have hLinv : (hs.localInverse L.γ _ _ hne) (L.γ (t₀ : ℂ)) = (t₀ : ℂ) :=
    (hs.eventually_left_inverse hne).self_of_nhds
  have hΨ := hs.to_localInverse hne
  have hcomp : DifferentiableAt ℂ (H ∘ (hs.localInverse L.γ _ _ hne)) (L.γ (t₀ : ℂ)) := by
    refine DifferentiableAt.comp _ ?_ (HasStrictDerivAt.hasDerivAt hΨ).differentiableAt
    rw [hLinv]; exact hHt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hR] with x hx
  simp only [Function.comp, hHdef, hx]

/-- Distinct points of the leg: the endpoints are isolated from each other. -/
theorem endpoints_ne : L.γ ((0 : ℝ) : ℂ) ≠ L.γ ((1 : ℝ) : ℂ) := fun h =>
  absurd (L.injOn (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) h) (by norm_num)

/-- Holomorphy at every point of `U` except the two endpoints. -/
theorem differentiableAt_of_ne_endpoints {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ}
    (hc : ContinuousOn G U) (hd : DifferentiableOn ℂ G (U \ L.arc)) {w : ℂ} (hw : w ∈ U)
    (h0 : w ≠ L.γ ((0 : ℝ) : ℂ)) (h1 : w ≠ L.γ ((1 : ℝ) : ℂ)) : DifferentiableAt ℂ G w := by
  by_cases hr : w ∈ L.range
  · obtain ⟨s, hs, rfl⟩ := hr
    have hs0 : s ≠ 0 := fun h => h0 (by rw [h])
    have hs1 : s ≠ 1 := fun h => h1 (by rw [h])
    exact L.differentiableAt_arc hU hc hd
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ hw
  · refine hd.differentiableAt (Filter.mem_of_superset
      ((hU.inter L.isCompact_range.isClosed.isOpen_compl).mem_nhds ⟨hw, hr⟩) ?_)
    exact fun v hv => ⟨hv.1, fun h => hv.2 (L.arc_subset_range h)⟩

theorem ne_of_dist_lt {a b w : ℂ} (hw : dist w a < ‖a - b‖) (_hwa : w ≠ a) : w ≠ b := by
  rintro rfl
  rw [dist_eq_norm, norm_sub_rev] at hw
  exact lt_irrefl _ hw

/-- **Arc-Morera removability.** A function continuous on an open set `U` and holomorphic on
`U ∖ γ((0,1))` is holomorphic on `U` (endpoints of the leg included). -/
theorem differentiableOn_of_arc {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} (hc : ContinuousOn G U)
    (hd : DifferentiableOn ℂ G (U \ L.arc)) : DifferentiableOn ℂ G U := by
  have hdpos : 0 < ‖L.γ ((0 : ℝ) : ℂ) - L.γ ((1 : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr L.endpoints_ne)
  intro z hz
  suffices h : DifferentiableAt ℂ G z from h.differentiableWithinAt
  by_cases h0 : z = L.γ ((0 : ℝ) : ℂ)
  · subst h0
    have hA : AnalyticAt ℂ G (L.γ ((0 : ℝ) : ℂ)) := by
      refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hc.continuousAt (hU.mem_nhds hz))
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [(hU.inter isOpen_ball).mem_nhds ⟨hz, mem_ball_self hdpos⟩] with w hw hwe
      exact L.differentiableAt_of_ne_endpoints hU hc hd hw.1 hwe
        (ne_of_dist_lt hw.2 hwe)
    exact hA.differentiableAt
  by_cases h1 : z = L.γ ((1 : ℝ) : ℂ)
  · subst h1
    have hdpos' : 0 < ‖L.γ ((1 : ℝ) : ℂ) - L.γ ((0 : ℝ) : ℂ)‖ := by
      rwa [norm_sub_rev]
    have hA : AnalyticAt ℂ G (L.γ ((1 : ℝ) : ℂ)) := by
      refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hc.continuousAt (hU.mem_nhds hz))
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [(hU.inter isOpen_ball).mem_nhds ⟨hz, mem_ball_self hdpos'⟩] with w hw hwe
      exact L.differentiableAt_of_ne_endpoints hU hc hd hw.1
        (ne_of_dist_lt hw.2 hwe) hwe
    exact hA.differentiableAt
  exact L.differentiableAt_of_ne_endpoints hU hc hd hz h0 h1

end AnalyticLeg

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.AnalyticLeg.differentiableOn_of_arc
#print axioms CatalanCore.Uniform.Decay.Machine.differentiableOn_of_continuousOn_off_real
