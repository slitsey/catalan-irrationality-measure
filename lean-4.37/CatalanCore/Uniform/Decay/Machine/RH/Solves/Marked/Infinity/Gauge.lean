module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity.PhaseLimit
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.InfinityExtension
public import CatalanCore.Uniform.Decay.Machine.RH.Limit.Infinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology Set Complex Metric Bornology CatalanMeasure.Parametric

theorem normalizedExponential_analytic {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) {R : ℝ}
    (hR : 0 ≤ R) (hL : -C.uL ≤ R) (hM : C.m₂ ≤ R) {z : ℂ} (hz : z ∈ exterior R) :
    AnalyticAt ℂ (normalizedExponential C j a) z :=
  (exponential_analytic C j a hL hM hz).mul (analyticAt_id.zpow (exterior_nonzero hR hz))

theorem normalizedExponential_full_limit {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) :
    Tendsto (normalizedExponential C j a) (cobounded ℂ)
      (𝓝 (Complex.exp (((P.n0 * j : ℝ) : ℂ) * (C.l a : ℂ)))) := by
  let R : ℝ := max 1 (max (-C.uL) C.m₂)
  have hR : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hL : -C.uL ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hM : C.m₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  apply tendsto_infty_of_nonreal (exterior_open R) (exterior_cobounded R)
    (fun z hz => (normalizedExponential_analytic C j a hR hL hM hz).continuousAt.continuousWithinAt)
  exact normalizedExponential_limit C j a

theorem normalizedExponential_ne_zero {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4)
    {z : ℂ} (hz : z ≠ 0) : normalizedExponential C j a z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ hz)

noncomputable def inverseGauge {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) : ℂ → ℂ :=
  LimitProof.inftyExtension (normalizedExponential C j a)
    (Complex.exp (((P.n0 * j : ℝ) : ℂ) * (C.l a : ℂ)))

theorem inverseGauge_zero {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) :
    inverseGauge C j a 0 = Complex.exp (((P.n0 * j : ℝ) : ℂ) * (C.l a : ℂ)) := by
  exact LimitProof.inftyExtension_zero _ _

theorem inverseGauge_eq {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) {w : ℂ} (hw : w ≠ 0) :
    inverseGauge C j a w = normalizedExponential C j a w⁻¹ := LimitProof.inftyExtension_eq hw

theorem inverseGauge_ne_zero {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) (w : ℂ) :
    inverseGauge C j a w ≠ 0 := by
  by_cases hw : w = 0
  · subst w
    rw [inverseGauge_zero]
    exact Complex.exp_ne_zero _
  · rw [inverseGauge_eq C j a hw]
    exact normalizedExponential_ne_zero C j a (inv_ne_zero hw)

theorem exists_inverseGauge_disc {P : Parameters} (C : Curve P) :
    ∃ r > (0 : ℝ), ∀ j a, AnalyticOnNhd ℂ (inverseGauge C j a) (ball (0 : ℂ) r) := by
  let R : ℝ := max 1 (max (-C.uL) C.m₂)
  have hR : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hL : -C.uL ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hM : C.m₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨r, hr, hrU⟩ := LimitProof.exists_infty_radius (exterior_cobounded R)
  refine ⟨r, hr, ?_⟩
  intro j a
  have hd : DifferentiableOn ℂ (inverseGauge C j a) (ball (0 : ℂ) r) :=
    LimitProof.inftyExtension_differentiableOn hr
      (fun z hz => (normalizedExponential_analytic C j a hR hL hM hz).differentiableAt.differentiableWithinAt)
      (normalizedExponential_full_limit C j a) hrU
  exact hd.analyticOnNhd isOpen_ball

theorem normalizedExponential_pow {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4)
    {z : ℂ} (hz : z ≠ 0) : normalizedExponential C j a z = normalizedExponential C 1 a z ^ j := by
  have he : exponential C j a z = exponential C 1 a z ^ j := by
    unfold exponential
    have hc : (((P.n0 * j : ℝ) : ℂ) * phase C a z) = (j : ℂ) * (((P.n0 : ℝ) : ℂ) * phase C a z) := by
      push_cast
      ring
    rw [hc, Complex.exp_natCast_mul]
    simp only [Nat.cast_one, mul_one]
  have hn : -nominalPower P j a = (-nominalPower P 1 a) * (j : ℤ) := by
    unfold nominalPower
    push_cast
    ring
  unfold normalizedExponential
  rw [he, hn, _root_.zpow_mul, zpow_natCast, mul_pow]

theorem inverseGauge_pow {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) (w : ℂ) :
    inverseGauge C j a w = inverseGauge C 1 a w ^ j := by
  by_cases hw : w = 0
  · subst w
    rw [inverseGauge_zero, inverseGauge_zero]
    have hc : (((P.n0 * j : ℝ) : ℂ) * (C.l a : ℂ)) = (j : ℂ) * (((P.n0 : ℝ) : ℂ) * (C.l a : ℂ)) := by
      push_cast
      ring
    rw [hc, Complex.exp_natCast_mul]
    simp only [Nat.cast_one, mul_one]
  · rw [inverseGauge_eq C j a hw, inverseGauge_eq C 1 a hw]
    exact normalizedExponential_pow C j a (inv_ne_zero hw)

#print axioms exists_inverseGauge_disc
#print axioms inverseGauge_pow

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
