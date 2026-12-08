module

public import CatalanCore.Uniform.Decay.Machine.Plemelj
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# CR (cauchy-4), the end estimate by area averages (curve-free)

Replaces the pointwise end hypothesis `hend` of `CauchyRep`.  For ANY finite measure `ν` with no atom at
`a`, the area average `δ⁻¹ ∫_{B(a,δ)} |C[ν]| dA` tends to `0` (Tonelli, `∫_{B(a,δ)} |z-s|⁻¹ dA ≤
3πδ·min(1, 2δ/|s-a|)`, dominated convergence); and a function holomorphic on a punctured disc whose area
averages are `o(δ)` is `o(1/|z-a|)` (sub-mean-value property on `B(w, |w-a|/2)`).  No density bound at the
end is needed.
-/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology Metric Set Complex
open scoped ENNReal Real

/-! ## Sub-mean-value property over a disc -/

/-- On a circle: `2π |f w|` is at most the integral of `|f|` over the circle (angle in `(-π,π)`). -/
theorem circle_lintegral_ge {f : ℂ → ℂ} {w : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hf : DifferentiableOn ℂ f (ball w ρ)) :
    ENNReal.ofReal (2 * π * ‖f w‖) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ‖f (circleMap w r θ)‖ := by
  have hcl : closure (ball w |r|) ⊆ ball w ρ := by
    rw [abs_of_pos hr, closure_ball w hr.ne']
    exact closedBall_subset_ball hrρ
  have hdc : DiffContOnCl ℂ f (ball w |r|) :=
    (hf.mono hcl).diffContOnCl
  have havg : Real.circleAverage f w r = f w := hdc.circleAverage
  have hmem : ∀ θ, circleMap w r θ ∈ ball w ρ := fun θ =>
    (sphere_subset_closedBall.trans (closedBall_subset_ball hrρ)) (circleMap_mem_sphere w hr.le θ)
  have hφc : Continuous fun θ => ‖f (circleMap w r θ)‖ :=
    (hf.continuousOn.comp_continuous (continuous_circleMap w r) hmem).norm
  have h1 : ∫ θ in (0:ℝ)..2 * π, f (circleMap w r θ) = (2 * π : ℝ) • f w := by
    have := havg
    rw [Real.circleAverage_def] at this
    rw [← this, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hnorm : 2 * π * ‖f w‖ ≤ ∫ θ in (0:ℝ)..2 * π, ‖f (circleMap w r θ)‖ := by
    calc 2 * π * ‖f w‖ = ‖(2 * π : ℝ) • f w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ = ‖∫ θ in (0:ℝ)..2 * π, f (circleMap w r θ)‖ := by rw [h1]
      _ ≤ _ := intervalIntegral.norm_integral_le_integral_norm (by positivity)
  have hper : Function.Periodic (fun θ => ‖f (circleMap w r θ)‖) (2 * π) :=
    fun θ => by simp [periodic_circleMap w r θ]
  have hshift : ∫ θ in (0:ℝ)..2 * π, ‖f (circleMap w r θ)‖ = ∫ θ in (-π)..π, ‖f (circleMap w r θ)‖ := by
    have := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add] at this
    rw [this]
    congr 1; ring
  have hIoo : ∫ θ in (-π)..π, ‖f (circleMap w r θ)‖ = ∫ θ in Ioo (-π) π, ‖f (circleMap w r θ)‖ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  have hint : IntegrableOn (fun θ => ‖f (circleMap w r θ)‖) (Ioo (-π) π) :=
    (hφc.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun θ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hnorm.trans (by rw [hshift, hIoo]))

/-- **Sub-mean-value property over a disc.** -/
theorem pi_mul_sq_norm_le_lintegral {f : ℂ → ℂ} {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball w ρ)) :
    ENNReal.ofReal (π * ρ ^ 2 * ‖f w‖) ≤ ∫⁻ z in ball w ρ, ENNReal.ofReal ‖f z‖ := by
  classical
  set fm : ℂ → ℂ := (ball w ρ).piecewise f (fun _ => 0) with hfm
  have hfmeas : Measurable fm :=
    hf.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  set g : ℂ → ℝ≥0∞ := fun u =>
    (ball (0:ℂ) ρ).indicator (fun u => ENNReal.ofReal ‖fm (w + u)‖) u with hgdef
  have hgm : Measurable g :=
    (hfmeas.comp (measurable_const_add w)).norm.ennreal_ofReal.indicator measurableSet_ball
  have hg : ∫⁻ z in ball w ρ, ENNReal.ofReal ‖f z‖ = ∫⁻ u, g u := by
    have e1 : ∫⁻ z in ball w ρ, ENNReal.ofReal ‖f z‖ =
        ∫⁻ z, (ball w ρ).indicator (fun z => ENNReal.ofReal ‖fm z‖) z := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ ball w ρ <;> simp [hz, hfm]
    rw [e1, ← lintegral_add_left_eq_self (fun z => (ball w ρ).indicator
      (fun z => ENNReal.ofReal ‖fm z‖) z) w]
    refine lintegral_congr fun u => ?_
    have : w + u ∈ ball w ρ ↔ u ∈ ball (0:ℂ) ρ := by simp [mem_ball, dist_eq_norm]
    by_cases hu : u ∈ ball (0:ℂ) ρ
    · simp [hgdef, hu, this.2 hu]
    · simp [hgdef, hu, mt this.1 hu]
  have hpolar := Complex.lintegral_comp_polarCoord_symm g
  rw [_root_.polarCoord_target] at hpolar
  simp only [Complex.polarCoord_symm_apply] at hpolar
  rw [← hg] at hpolar
  rw [← hpolar]
  have hpc : ∀ r θ : ℝ, (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) = circleMap 0 r θ := by
    intro r θ
    simp [circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hgval : ∀ r θ : ℝ, 0 < r → r < ρ →
      g ((r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) = ENNReal.ofReal ‖f (circleMap w r θ)‖ := by
    intro r θ hr hrρ
    rw [hpc]
    have h1 : circleMap 0 r θ ∈ ball (0:ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hrρ
    have h2 : w + circleMap 0 r θ = circleMap w r θ := by simp [circleMap, add_assoc]
    have h3 : circleMap w r θ ∈ ball w ρ :=
      (sphere_subset_closedBall.trans (closedBall_subset_ball hrρ)) (circleMap_mem_sphere w hr.le θ)
    have h4 : fm (w + circleMap 0 r θ) = f (circleMap w r θ) := by
      rw [h2]; simp [hfm, Set.piecewise, h3]
    simp only [hgdef, indicator_of_mem h1, h4]
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      g ((p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I)) := by
    refine measurable_fst.ennreal_ofReal.smul (hgm.comp ?_)
    fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
  have hIcc : ∫⁻ r in Ioo (0:ℝ) ρ, ENNReal.ofReal r = ENNReal.ofReal (ρ ^ 2 / 2) := by
    refine (ofReal_integral_eq_lintegral_ofReal (f := fun r : ℝ => r)
      ((continuous_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => hr.1.le)).symm.trans ?_
    congr 1
    have h0 : ∫ t in (0:ℝ)..ρ, t = ρ ^ 2 / 2 := by simp [integral_id]
    rw [intervalIntegral.integral_of_le hρ.le] at h0
    rw [← integral_Ioc_eq_integral_Ioo]
    exact h0
  calc ENNReal.ofReal (π * ρ ^ 2 * ‖f w‖)
      = ∫⁻ r in Ioo (0:ℝ) ρ, ENNReal.ofReal r * ENNReal.ofReal (2 * π * ‖f w‖) := by
        rw [lintegral_mul_const _ ENNReal.measurable_ofReal, hIcc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ r in Ioo (0:ℝ) ρ, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r •
          g ((r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        simp only [smul_eq_mul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl ?_
        rw [lintegral_congr fun θ => hgval r θ hr.1 hr.2]
        exact circle_lintegral_ge hr.1 hr.2 hf
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

/-! ## Radial integrals over a disc -/

theorem polar_symm_eq (r θ : ℝ) :
    (r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) = circleMap 0 r θ := by
  simp [circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Integration of a radial function over a disc: `∫_{B(0,δ)} φ(|u|) dA = 2π ∫_0^δ r φ(r) dr`. -/
theorem lintegral_ball_radial (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) (δ : ℝ) :
    ∫⁻ u in ball (0:ℂ) δ, φ ‖u‖ = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioo (0:ℝ) δ, ENNReal.ofReal r * φ r := by
  classical
  set g : ℂ → ℝ≥0∞ := (ball (0:ℂ) δ).indicator (fun u => φ ‖u‖) with hgdef
  have hgm : Measurable g := (hφ.comp measurable_norm).indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball]
  have hpolar := Complex.lintegral_comp_polarCoord_symm g
  rw [_root_.polarCoord_target] at hpolar
  simp only [Complex.polarCoord_symm_apply] at hpolar
  rw [← hpolar]
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
      g ((p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I)) := by
    refine measurable_fst.ennreal_ofReal.smul (hgm.comp ?_)
    fun_prop
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0:ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r •
      g ((r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
      ENNReal.ofReal (2 * π) * (Iio δ).indicator (fun r => ENNReal.ofReal r * φ r) r := by
    intro r hr
    have hr' : (0:ℝ) < r := hr
    have hgv : ∀ θ : ℝ, g ((r : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
        (Iio δ).indicator (fun r => φ r) r := by
      intro θ
      rw [polar_symm_eq, hgdef]
      simp only [Set.indicator, mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr', mem_Iio]
    simp only [hgv, smul_eq_mul, setLIntegral_const, Real.volume_Ioo]
    by_cases hrδ : r < δ
    · simp only [Set.indicator, mem_Iio, hrδ, if_true]
      rw [mul_comm]
      congr 1
      rw [show π - -π = 2 * π by ring]
    · simp [Set.indicator, hrδ]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  congr 2
  ext x; simp [and_comm]

/-! ## The kernel `|z - s|⁻¹` over a disc -/

theorem volume_ball_eq (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball a r) = ENNReal.ofReal (π * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

/-- The bound for `∫_{B(a,δ)} |z-s|⁻¹ dA`: `2πδ²/|s-a|` far away, `3πδ` near. -/
noncomputable def kerBound (a : ℂ) (δ : ℝ) (s : ℂ) : ℝ≥0∞ :=
  if 2 * δ ≤ ‖s - a‖ then ENNReal.ofReal (2 * π * δ ^ 2 / ‖s - a‖) else ENNReal.ofReal (3 * π * δ)

theorem measurable_kerBound (a : ℂ) (δ : ℝ) : Measurable (kerBound a δ) := by
  unfold kerBound
  refine Measurable.ite (measurableSet_le measurable_const (by fun_prop)) ?_ measurable_const
  exact (measurable_const.div (by fun_prop)).ennreal_ofReal

theorem lintegral_ball_inv_far {a s : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : 2 * δ ≤ ‖s - a‖) :
    ∫⁻ z in ball a δ, ENNReal.ofReal ‖z - s‖⁻¹ ≤ ENNReal.ofReal (2 * π * δ ^ 2 / ‖s - a‖) := by
  have hsa : 0 < ‖s - a‖ := by linarith
  have hpt : ∀ z ∈ ball a δ, ENNReal.ofReal ‖z - s‖⁻¹ ≤ ENNReal.ofReal (2 / ‖s - a‖) := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    have hza : ‖z - a‖ < δ := by simpa [dist_eq_norm] using hz
    have h1 : ‖s - a‖ ≤ ‖z - s‖ + ‖z - a‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub s z a
      rwa [norm_sub_rev s z] at this
    have h2 : ‖s - a‖ / 2 < ‖z - s‖ := by linarith
    calc ‖z - s‖⁻¹ ≤ (‖s - a‖ / 2)⁻¹ := inv_anti₀ (by positivity) h2.le
      _ = 2 / ‖s - a‖ := by rw [inv_div]
  calc ∫⁻ z in ball a δ, ENNReal.ofReal ‖z - s‖⁻¹
      ≤ ∫⁻ z in ball a δ, ENNReal.ofReal (2 / ‖s - a‖) := setLIntegral_mono' measurableSet_ball hpt
    _ = ENNReal.ofReal (2 * π * δ ^ 2 / ‖s - a‖) := by
        rw [setLIntegral_const, volume_ball_eq a hδ.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

theorem lintegral_ball_inv_near (a s : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in ball a δ, ENNReal.ofReal ‖z - s‖⁻¹ ≤ ENNReal.ofReal (3 * π * δ) := by
  have hpt : ∀ z ∈ ball a δ, ENNReal.ofReal ‖z - s‖⁻¹ ≤
      (ball s δ).indicator (fun z => ENNReal.ofReal ‖z - s‖⁻¹) z + ENNReal.ofReal δ⁻¹ := by
    intro z hz
    by_cases hzs : z ∈ ball s δ
    · simp [hzs]
    · have : δ ≤ ‖z - s‖ := by simpa [dist_eq_norm] using hzs
      simp only [hzs, not_false_eq_true, indicator_of_notMem, zero_add]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ this)
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal ‖z - s‖⁻¹ := by fun_prop
  calc ∫⁻ z in ball a δ, ENNReal.ofReal ‖z - s‖⁻¹
      ≤ ∫⁻ z in ball a δ, ((ball s δ).indicator (fun z => ENNReal.ofReal ‖z - s‖⁻¹) z +
          ENNReal.ofReal δ⁻¹) := setLIntegral_mono' measurableSet_ball hpt
    _ = (∫⁻ z in ball a δ, (ball s δ).indicator (fun z => ENNReal.ofReal ‖z - s‖⁻¹) z) +
          ∫⁻ z in ball a δ, ENNReal.ofReal δ⁻¹ :=
        lintegral_add_right _ measurable_const
    _ ≤ (∫⁻ z, (ball s δ).indicator (fun z => ENNReal.ofReal ‖z - s‖⁻¹) z) +
          ENNReal.ofReal (π * δ) := by
        refine add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
        rw [setLIntegral_const, volume_ball_eq a hδ.le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; field_simp; exact le_rfl)
    _ ≤ ENNReal.ofReal (2 * π * δ) + ENNReal.ofReal (π * δ) := by
        refine add_le_add ?_ le_rfl
        rw [lintegral_indicator measurableSet_ball]
        have e1 : ∫⁻ z in ball s δ, ENNReal.ofReal ‖z - s‖⁻¹ =
            ∫⁻ u in ball (0:ℂ) δ, ENNReal.ofReal ‖u‖⁻¹ := by
          have hp := measurePreserving_sub_right (volume : Measure ℂ) s
          have := hp.setLIntegral_comp_preimage (measurableSet_ball : MeasurableSet (ball (0:ℂ) δ))
            (f := fun u : ℂ => ENNReal.ofReal ‖u‖⁻¹) (by fun_prop)
          rw [← this]
          congr 2
          ext x; simp [mem_ball, dist_eq_norm]
        rw [e1]
        have e2 := lintegral_ball_radial (fun r => ENNReal.ofReal r⁻¹) (by fun_prop) δ
        rw [e2]
        have e3 : ∫⁻ r in Ioo (0:ℝ) δ, ENNReal.ofReal r * ENNReal.ofReal r⁻¹ =
            ∫⁻ r in Ioo (0:ℝ) δ, 1 := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [← ENNReal.ofReal_mul hr.1.le, mul_inv_cancel₀ hr.1.ne', ENNReal.ofReal_one]
        rw [e3, setLIntegral_const, Real.volume_Ioo, one_mul, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (3 * π * δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ## Fubini over a disc and the limit -/

theorem lintegral_ball_kerBound_le (a s : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in ball a δ, ENNReal.ofReal ‖z - s‖⁻¹ ≤ kerBound a δ s := by
  unfold kerBound
  split_ifs with h
  · exact lintegral_ball_inv_far hδ h
  · exact lintegral_ball_inv_near a s hδ

theorem lintegral_ball_transform_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (w : X → ℝ≥0∞) (s : X → ℂ) (hw : AEMeasurable w ν) (hs : AEMeasurable s ν) (a : ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∫⁻ z in ball a δ, ∫⁻ x, w x * ENNReal.ofReal ‖z - s x‖⁻¹ ∂ν ≤
      ∫⁻ x, w x * kerBound a δ (s x) ∂ν := by
  have hm : AEMeasurable (Function.uncurry fun (z : ℂ) (x : X) => w x * ENNReal.ofReal ‖z - s x‖⁻¹)
      ((volume.restrict (ball a δ)).prod ν) := by
    have h1 : AEMeasurable (fun p : ℂ × X => w p.2) ((volume.restrict (ball a δ)).prod ν) := hw.comp_snd
    have h2 : AEMeasurable (fun p : ℂ × X => ENNReal.ofReal ‖p.1 - s p.2‖⁻¹)
        ((volume.restrict (ball a δ)).prod ν) :=
      ((measurable_fst.aemeasurable.sub hs.comp_snd).norm.inv).ennreal_ofReal
    exact h1.mul h2
  rw [lintegral_lintegral_swap hm]
  refine lintegral_mono fun x => ?_
  rw [lintegral_const_mul'' _ (by fun_prop)]
  exact mul_le_mul' le_rfl (lintegral_ball_kerBound_le a (s x) hδ)

theorem kerBound_scaled_le (a s : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal δ⁻¹ * kerBound a δ s ≤ ENNReal.ofReal (3 * π) := by
  unfold kerBound
  split_ifs with h
  · have hsa : 0 < ‖s - a‖ := by linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : δ⁻¹ * (2 * π * δ ^ 2 / ‖s - a‖) = π * (2 * δ / ‖s - a‖) := by field_simp
    rw [this]
    have h2 : 2 * δ / ‖s - a‖ ≤ 1 := by rw [div_le_one hsa]; exact h
    nlinarith [Real.pi_pos]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

theorem kerBound_scaled_tendsto {a s : ℂ} (hs : s ≠ a) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ * kerBound a δ s) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < ‖s - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs)
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal δ⁻¹ * kerBound a δ s =
      ENNReal.ofReal (2 * π / ‖s - a‖ * δ) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < ‖s - a‖ / 2 by positivity)] with δ hδ
    have h2 : 2 * δ ≤ ‖s - a‖ := by linarith [hδ.2]
    unfold kerBound
    rw [if_pos h2, ← ENNReal.ofReal_mul (by exact inv_nonneg.2 hδ.1.le)]
    congr 1
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have : Tendsto (fun δ : ℝ => 2 * π / ‖s - a‖ * δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ => 2 * π / ‖s - a‖ * δ) (𝓝 0) (𝓝 0) := by
      have := (tendsto_const_nhds (x := (2 * π / ‖s - a‖))).mul
        (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0))
      simpa using this
    exact h0.mono_left nhdsWithin_le_nhds
  simpa using (ENNReal.tendsto_ofReal this)

theorem tendsto_kerBound_avg {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (w : X → ℝ≥0∞) (s : X → ℂ) (hw : AEMeasurable w ν) (hs : AEMeasurable s ν)
    (hwfin : ∫⁻ x, w x ∂ν ≠ ∞) (a : ℂ) (hae : ∀ᵐ x ∂ν, s x ≠ a) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ * ∫⁻ x, w x * kerBound a δ (s x) ∂ν) (𝓝[>] 0) (𝓝 0) := by
  set w' := hw.mk w with hw'def
  set s' := hs.mk s with hs'def
  have hw' : Measurable w' := hw.measurable_mk
  have hs' : Measurable s' := hs.measurable_mk
  have hcongr : ∀ δ, ∫⁻ x, w x * kerBound a δ (s x) ∂ν = ∫⁻ x, w' x * kerBound a δ (s' x) ∂ν :=
    fun δ => lintegral_congr_ae (by
      filter_upwards [hw.ae_eq_mk, hs.ae_eq_mk] with x h1 h2
      rw [h1, h2])
  simp_rw [hcongr]
  have hfin' : ∫⁻ x, w' x ∂ν ≠ ∞ := by rwa [← lintegral_congr_ae hw.ae_eq_mk]
  have hae' : ∀ᵐ x ∂ν, s' x ≠ a := by
    filter_upwards [hae, hs.ae_eq_mk] with x h1 h2
    rw [hs'def, ← h2]; exact h1
  have hfac : ∀ δ : ℝ, ENNReal.ofReal δ⁻¹ * ∫⁻ x, w' x * kerBound a δ (s' x) ∂ν =
      ∫⁻ x, w' x * (ENNReal.ofReal δ⁻¹ * kerBound a δ (s' x)) ∂ν := by
    intro δ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x; ring
  simp_rw [hfac]
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0:ℝ))
    (F := fun δ x => w' x * (ENNReal.ofReal δ⁻¹ * kerBound a δ (s' x))) (f := fun _ => 0)
    (bound := fun x => w' x * ENNReal.ofReal (3 * π)) ?_ ?_ ?_ ?_
  · simpa using hlim
  · exact Eventually.of_forall fun δ =>
      hw'.mul (measurable_const.mul ((measurable_kerBound a δ).comp hs'))
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Eventually.of_forall fun x => mul_le_mul' le_rfl (kerBound_scaled_le a (s' x) hδ)
  · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top hfin' ENNReal.ofReal_ne_top
  · filter_upwards [hae', ae_lt_top hw' hfin'] with x hx hwx
    have := kerBound_scaled_tendsto hx
    have h2 := ENNReal.Tendsto.const_mul this (Or.inr hwx.ne)
    simpa using h2

/-! ## Removability from small area averages -/

theorem littleO_of_area_small {F : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (ball a r \ {a}))
    (hsmall : Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ * ∫⁻ z in ball a δ, ENNReal.ofReal ‖F z‖)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ ε > 0, ∃ r' > 0, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r' → ‖F z‖ ≤ ε / ‖z - a‖ := by
  intro ε hε
  set η : ℝ := ε * π / 9 with hη
  have hηpos : 0 < η := by positivity
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal δ⁻¹ * ∫⁻ z in ball a δ, ENNReal.ofReal ‖F z‖ <
      ENNReal.ofReal η := hsmall.eventually (gt_mem_nhds (by simpa using hηpos))
  obtain ⟨r1, hr1, hr1b⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hev.and self_mem_nhdsWithin)
  have hr1' : 0 < r1 := hr1
  refine ⟨min (2 * r1 / 3) (2 * r / 3), lt_min (by positivity) (by positivity), fun z hz0 hz => ?_⟩
  set d := ‖z - a‖ with hd
  have hd1 : d < 2 * r1 / 3 := lt_of_lt_of_le hz (min_le_left _ _)
  have hd2 : d < 2 * r / 3 := lt_of_lt_of_le hz (min_le_right _ _)
  have hsub : ball z (d / 2) ⊆ ball a r \ {a} := by
    intro w hw
    have hwz : ‖w - z‖ < d / 2 := by simpa [dist_eq_norm] using hw
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]
      calc ‖w - a‖ = ‖(w - z) + (z - a)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - a‖ := norm_add_le _ _
        _ < d / 2 + d := by linarith
        _ < r := by linarith
    · intro h
      have hwa : w = a := h
      subst hwa
      have : ‖w - z‖ = d := by rw [hd, norm_sub_rev]
      linarith
  have hg : DifferentiableOn ℂ (fun w => (w - a) * F w) (ball z (d / 2)) := fun w hw =>
    ((differentiableAt_id.sub_const a).differentiableWithinAt.mul
      (((hF w (hsub hw)).differentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hsub hw))).differentiableWithinAt))
  have h1 := pi_mul_sq_norm_le_lintegral (show 0 < d / 2 by positivity) hg
  have hbd : ∀ w ∈ ball z (d / 2), ENNReal.ofReal ‖(w - a) * F w‖ ≤
      ENNReal.ofReal (3 * d / 2) * ENNReal.ofReal ‖F w‖ := by
    intro w hw
    have hwz : ‖w - z‖ < d / 2 := by simpa [dist_eq_norm] using hw
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖w - a‖ = ‖(w - z) + (z - a)‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z - a‖ := norm_add_le _ _
      _ ≤ 3 * d / 2 := by linarith
  have h2 : ∫⁻ w in ball z (d / 2), ENNReal.ofReal ‖(w - a) * F w‖ ≤
      ENNReal.ofReal (3 * d / 2) * ∫⁻ w in ball a (3 * d / 2), ENNReal.ofReal ‖F w‖ := by
    calc ∫⁻ w in ball z (d / 2), ENNReal.ofReal ‖(w - a) * F w‖
        ≤ ∫⁻ w in ball z (d / 2), ENNReal.ofReal (3 * d / 2) * ENNReal.ofReal ‖F w‖ :=
          setLIntegral_mono' measurableSet_ball hbd
      _ = ENNReal.ofReal (3 * d / 2) * ∫⁻ w in ball z (d / 2), ENNReal.ofReal ‖F w‖ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (lintegral_mono_set ?_)
          intro w hw
          have hwz : ‖w - z‖ < d / 2 := by simpa [dist_eq_norm] using hw
          rw [mem_ball, dist_eq_norm]
          calc ‖w - a‖ = ‖(w - z) + (z - a)‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z - a‖ := norm_add_le _ _
            _ < 3 * d / 2 := by linarith
  have hc : 0 < 3 * d / 2 := by positivity
  have hr3 : 3 * d / 2 ∈ Ioo (0:ℝ) r1 := ⟨hc, by linarith⟩
  have h3 := (hr1b hr3).1
  have h4 : ∫⁻ w in ball a (3 * d / 2), ENNReal.ofReal ‖F w‖ ≤ ENNReal.ofReal (η * (3 * d / 2)) := by
    set I := ∫⁻ w in ball a (3 * d / 2), ENNReal.ofReal ‖F w‖ with hI
    have e : I = ENNReal.ofReal (3 * d / 2) * (ENNReal.ofReal (3 * d / 2)⁻¹ * I) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    rw [e, mul_comm η, ENNReal.ofReal_mul hc.le]
    exact mul_le_mul' le_rfl h3.le
  have h5 : ENNReal.ofReal (π * (d / 2) ^ 2 * ‖(z - a) * F z‖) ≤
      ENNReal.ofReal ((3 * d / 2) * (η * (3 * d / 2))) := by
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ ENNReal.ofReal (3 * d / 2) * ENNReal.ofReal (η * (3 * d / 2)) := mul_le_mul' le_rfl h4
      _ = _ := by rw [← ENNReal.ofReal_mul hc.le]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), norm_mul] at h5
  rw [le_div_iff₀ hz0]
  have hd0 : 0 < d := hz0
  have hpos : 0 < π * d ^ 2 / 4 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  have : π * (d / 2) ^ 2 * (d * ‖F z‖) ≤ (3 * d / 2) * (η * (3 * d / 2)) := h5
  have e2 : (3 * d / 2) * (η * (3 * d / 2)) = π * d ^ 2 / 4 * ε := by rw [hη]; ring
  nlinarith [this, e2]

/-! ## The leg transform -/

/-- The upper function of the leg transform: `∫ |h(t)| |z - γ t|⁻¹ dt`. -/
noncomputable def legU (L : AnalyticLeg) (h : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ‖h (t : ℂ)‖ * ENNReal.ofReal ‖z - L.γ (t : ℂ)‖⁻¹

theorem ofReal_norm_legTransform_le (L : AnalyticLeg) (h : ℂ → ℂ) (z : ℂ) :
    ENNReal.ofReal ‖legTransform L h z‖ ≤ legU L h z := by
  unfold legTransform legU
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc ENNReal.ofReal ‖∫ t in Ioc (0:ℝ) 1, kern h L.γ z (t : ℂ)‖
      ≤ ENNReal.ofReal (ENNReal.toReal (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ‖kern h L.γ z (t : ℂ)‖)) :=
        ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)
    _ ≤ ∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ‖kern h L.γ z (t : ℂ)‖ := ENNReal.ofReal_toReal_le
    _ = _ := by
        refine lintegral_congr fun t => ?_
        unfold kern
        rw [norm_div, div_eq_mul_inv, ENNReal.ofReal_mul (norm_nonneg _)]

theorem legU_area_small (L : AnalyticLeg) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h L.W) (a : ℂ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ * ∫⁻ z in ball a δ, legU L h z) (𝓝[>] 0) (𝓝 0) := by
  set ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1) with hν
  have hch : ContinuousOn (fun t : ℝ => h (t : ℂ)) (Icc 0 1) :=
    hh.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have hcs : ContinuousOn (fun t : ℝ => L.γ (t : ℂ)) (Icc 0 1) :=
    L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have hw : AEMeasurable (fun t : ℝ => ENNReal.ofReal ‖h (t : ℂ)‖) ν :=
    ((hch.norm.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal
  have hs : AEMeasurable (fun t : ℝ => L.γ (t : ℂ)) ν :=
    (hcs.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hfin : ∫⁻ t, ENNReal.ofReal ‖h (t : ℂ)‖ ∂ν ≠ ∞ := by
    have : IntegrableOn (fun t : ℝ => ‖h (t : ℂ)‖) (Ioc (0:ℝ) 1) :=
      (hch.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact this.lintegral_lt_top.ne
  have hae : ∀ᵐ t : ℝ ∂ν, L.γ (t : ℂ) ≠ a := by
    have hsub : {t : ℝ | t ∈ Ioc (0:ℝ) 1 ∧ L.γ (t : ℂ) = a}.Subsingleton := by
      intro t1 ht1 t2 ht2
      exact L.injOn (Ioc_subset_Icc_self ht1.1) (Ioc_subset_Icc_self ht2.1) (ht1.2.trans ht2.2.symm)
    rw [hν, ae_restrict_iff' measurableSet_Ioc]
    have h0 : volume {t : ℝ | t ∈ Ioc (0:ℝ) 1 ∧ L.γ (t : ℂ) = a} = 0 := hsub.measure_zero _
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) h0
    simp only [mem_setOf_eq, not_imp, not_not] at ht
    exact ht
  have hlim := tendsto_kerBound_avg ν _ _ hw hs hfin a hae
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun δ => zero_le') ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  refine mul_le_mul' le_rfl ?_
  unfold legU
  exact lintegral_ball_transform_le ν _ _ hw hs a hδ

/-! ## A growth bound `C |z-a|^(-β)`, `β < 1`, is `o(1)` in area average -/

theorem lintegral_ball_rpow {C β : ℝ} (hC : 0 ≤ C) (hβ : β < 1) (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in ball a δ, ENNReal.ofReal (C * ‖z - a‖ ^ (-β)) =
      ENNReal.ofReal (2 * π * C * δ ^ (2 - β) / (2 - β)) := by
  have hm : Measurable fun u : ℂ => ENNReal.ofReal (C * ‖u‖ ^ (-β)) := by fun_prop
  have e1 : ∫⁻ z in ball a δ, ENNReal.ofReal (C * ‖z - a‖ ^ (-β)) =
      ∫⁻ u in ball (0:ℂ) δ, ENNReal.ofReal (C * ‖u‖ ^ (-β)) := by
    have hp := measurePreserving_sub_right (volume : Measure ℂ) a
    have := hp.setLIntegral_comp_preimage (measurableSet_ball : MeasurableSet (ball (0:ℂ) δ))
      (f := fun u : ℂ => ENNReal.ofReal (C * ‖u‖ ^ (-β))) hm
    rw [← this]
    congr 2
    ext x; simp [mem_ball, dist_eq_norm]
  rw [e1]
  have e2 := lintegral_ball_radial (fun r => ENNReal.ofReal (C * r ^ (-β))) (by fun_prop) δ
  rw [e2]
  have e3 : ∫⁻ r in Ioo (0:ℝ) δ, ENNReal.ofReal r * ENNReal.ofReal (C * r ^ (-β)) =
      ∫⁻ r in Ioo (0:ℝ) δ, ENNReal.ofReal (C * r ^ (1 - β)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [← ENNReal.ofReal_mul hr.1.le]
    congr 1
    rw [show (1 - β) = 1 + -β by ring, Real.rpow_add hr.1, Real.rpow_one]
    ring
  rw [e3]
  have hint : IntegrableOn (fun r : ℝ => C * r ^ (1 - β)) (Ioo (0:ℝ) δ) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 (by linarith)).const_mul C
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
      mul_nonneg hC (Real.rpow_nonneg hr.1.le _)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith)]
  rw [show (1 - β + 1) = 2 - β by ring]
  field_simp
  ring

theorem tendsto_area_rpow {C β : ℝ} (hC : 0 ≤ C) (hβ : β < 1) (a : ℂ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal δ⁻¹ * ∫⁻ z in ball a δ, ENNReal.ofReal (C * ‖z - a‖ ^ (-β)))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ENNReal.ofReal δ⁻¹ *
      ∫⁻ z in ball a δ, ENNReal.ofReal (C * ‖z - a‖ ^ (-β)) =
      ENNReal.ofReal (2 * π * C / (2 - β) * δ ^ (1 - β)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    rw [lintegral_ball_rpow hC hβ a hδ', ← ENNReal.ofReal_mul (inv_nonneg.2 hδ'.le)]
    congr 1
    rw [show (2 - β) = (1 - β) + 1 by ring, Real.rpow_add hδ', Real.rpow_one]
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have h1 : Tendsto (fun δ : ℝ => δ ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0:ℝ) (1 - β) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun δ : ℝ => 2 * π * C / (2 - β) * δ ^ (1 - β)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.const_mul (2 * π * C / (2 - β))
  simpa using ENNReal.tendsto_ofReal h2

theorem aemeasurable_legU (L : AnalyticLeg) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h L.W) :
    AEMeasurable (legU L h) volume := by
  set ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1) with hν
  have hch : ContinuousOn (fun t : ℝ => h (t : ℂ)) (Icc 0 1) :=
    hh.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have hcs : ContinuousOn (fun t : ℝ => L.γ (t : ℂ)) (Icc 0 1) :=
    L.continuousOn_γ.comp Complex.continuous_ofReal.continuousOn (fun t ht => L.Icc_subset t ht)
  have hw : AEMeasurable (fun t : ℝ => ENNReal.ofReal ‖h (t : ℂ)‖) ν :=
    ((hch.norm.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal
  have hs : AEMeasurable (fun t : ℝ => L.γ (t : ℂ)) ν :=
    (hcs.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have hm : AEMeasurable (fun p : ℂ × ℝ => ENNReal.ofReal ‖h (p.2 : ℂ)‖ *
      ENNReal.ofReal ‖p.1 - L.γ (p.2 : ℂ)‖⁻¹) ((volume : Measure ℂ).prod ν) := by
    have h1 : AEMeasurable (fun p : ℂ × ℝ => ENNReal.ofReal ‖h (p.2 : ℂ)‖) ((volume : Measure ℂ).prod ν) :=
      hw.comp_snd
    have h2 : AEMeasurable (fun p : ℂ × ℝ => ENNReal.ofReal ‖p.1 - L.γ (p.2 : ℂ)‖⁻¹)
        ((volume : Measure ℂ).prod ν) :=
      ((measurable_fst.aemeasurable.sub hs.comp_snd).norm.inv).ennreal_ofReal
    exact h1.mul h2
  exact hm.lintegral_prod_right'

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.pi_mul_sq_norm_le_lintegral
#print axioms CatalanCore.Uniform.Decay.Machine.littleO_of_area_small
#print axioms CatalanCore.Uniform.Decay.Machine.legU_area_small
#print axioms CatalanCore.Uniform.Decay.Machine.tendsto_area_rpow
