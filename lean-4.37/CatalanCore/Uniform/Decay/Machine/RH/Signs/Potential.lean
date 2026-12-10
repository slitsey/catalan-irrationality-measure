module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.FoldPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.LogNorm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH
open Set Filter Topology Complex

/-- A continuous logarithmic modulus agreeing with log norm away from a small disc. -/
noncomputable def regularizedLogNorm (η : ℝ) (z : ℂ) : ℝ := Real.log (max ‖z‖ η)

theorem continuous_regularizedLogNorm {η : ℝ} (hη : 0 < η) :
    Continuous (regularizedLogNorm η) := by
  unfold regularizedLogNorm
  exact (continuous_norm.max continuous_const).log (fun z => ne_of_gt (hη.trans_le (le_max_right _ _)))

theorem regularizedLogNorm_eq {η : ℝ} {z : ℂ} (hz : η ≤ ‖z‖) :
    regularizedLogNorm η z = Real.log ‖z‖ := by
  simp only [regularizedLogNorm, max_eq_left hz]

theorem hasDerivAt_regularizedLogNorm {η : ℝ} {q : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hq : HasDerivAt q v t) (hη : 0 < η) (hz : η < ‖q t‖) :
    HasDerivAt (fun s => regularizedLogNorm η (q s)) (v / q t).re t := by
  have hd := hasDerivAt_log_norm hq (norm_pos_iff.mp (hη.trans hz))
  apply hd.congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.norm.eventually (Ioi_mem_nhds hz)] with s hs
  exact regularizedLogNorm_eq hs.le

/-- A real primitive with globally continuous, reflected logarithmic corrections. -/
noncomputable def correctedPotential (f : ℂ → ℂ) (α β κ η : ℝ) (z : ℂ) : ℝ :=
  (f (upperFold z)).re + α * Real.log ‖upperFold z + Beta.sqUpper (upperFold z)‖ +
    β * regularizedLogNorm η (z - 1) + κ * regularizedLogNorm η z

theorem continuous_correctedPotential {f : ℂ → ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {α β κ η : ℝ} (hη : 0 < η) :
    Continuous (correctedPotential f α β κ η) := by
  have hfc := hf.comp_continuous continuous_upperFold
    (fun z => by simpa [upperFold] using abs_nonneg z.im)
  have hZ : Continuous (fun z => upperFold z + Beta.sqUpper (upperFold z)) := by
    apply continuous_upperFold.add
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (Beta.continuousAt_sqUpper (by simpa [upperFold] using abs_nonneg z.im)).comp continuous_upperFold.continuousAt
  have hlog : Continuous (fun z => Real.log ‖upperFold z + Beta.sqUpper (upperFold z)‖) :=
    hZ.norm.log (fun z => norm_ne_zero_iff.mpr (Beta.add_sqUpper_ne_zero _))
  exact (((Complex.continuous_re.comp hfc).add (continuous_const.mul hlog)).add
    (continuous_const.mul ((continuous_regularizedLogNorm hη).comp (continuous_id.sub continuous_const)))).add
      (continuous_const.mul (continuous_regularizedLogNorm hη))

/-- The logarithmic corrections cancel the elementary terms in the sheet primitive. -/
theorem hasDerivAt_correctedPotential_line {f Y : ℂ → ℂ} {α β κ η : ℝ}
    {q : ℝ → ℂ} {v : ℂ} {t : ℝ} (hq : HasDerivAt q v t)
    (hz : 0 < (q t).im) (hη : 0 < η) (hz0 : η < ‖q t‖) (hz1 : η < ‖q t - 1‖)
    (hfd : HasDerivAt f (Y (q t) - (α : ℂ) / Beta.sqUpper (q t) -
      (β : ℂ) / (q t - 1) - (κ : ℂ) / q t) (q t)) :
    HasDerivAt (fun s => correctedPotential f α β κ η (q s)) (v * Y (q t)).re t := by
  have hsn : Beta.sqUpper (q t) ≠ 0 := by
    apply Beta.sqUpper_ne_zero <;> intro he <;> simp [he] at hz
  have hs : HasDerivAt Beta.sqUpper (q t / Beta.sqUpper (q t)) (q t) := by
    apply Beta.hasDerivAt_sqUpper
    · apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using hz
    · apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using hz
    · exact hsn
  have hdZ := hasDerivAt_log_norm (((hasDerivAt_id (q t)).add hs).scomp t hq)
    (Beta.add_sqUpper_ne_zero (q t))
  have hrat : (v * (1 + q t / Beta.sqUpper (q t))) /
      (q t + Beta.sqUpper (q t)) = v / Beta.sqUpper (q t) := by
    field_simp [hsn, Beta.add_sqUpper_ne_zero (q t)]
    ring
  have hdZ' : HasDerivAt (fun s => Real.log ‖q s + Beta.sqUpper (q s)‖)
      (v / Beta.sqUpper (q t)).re t := by
    convert hdZ using 1 <;> simp [smul_eq_mul, hrat]
  have hdf := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hfd.scomp t hq)
  have hd1 := hasDerivAt_regularizedLogNorm (hq.sub_const (1 : ℂ)) hη hz1
  have hd0 := hasDerivAt_regularizedLogNorm hq hη hz0
  have hall := ((hdf.add (hdZ'.const_mul α)).add (hd1.const_mul β)).add (hd0.const_mul κ)
  have halg : (v * (Y (q t) - (α : ℂ) / Beta.sqUpper (q t) -
      (β : ℂ) / (q t - 1) - (κ : ℂ) / q t)).re +
      α * (v / Beta.sqUpper (q t)).re + β * (v / (q t - 1)).re + κ * (v / q t).re =
      (v * Y (q t)).re := by
    have hh : v * (Y (q t) - (α : ℂ) / Beta.sqUpper (q t) -
        (β : ℂ) / (q t - 1) - (κ : ℂ) / q t) +
        (α : ℂ) * (v / Beta.sqUpper (q t)) + (β : ℂ) * (v / (q t - 1)) +
        (κ : ℂ) * (v / q t) = v * Y (q t) := by ring
    simpa only [Complex.add_re, Complex.re_ofReal_mul] using congrArg Complex.re hh
  have hd : HasDerivAt (fun s => (f (q s)).re + α * Real.log ‖q s + Beta.sqUpper (q s)‖ +
      β * regularizedLogNorm η (q s - 1) + κ * regularizedLogNorm η (q s)) (v * Y (q t)).re t := by
    convert hall using 1
    · ext s
      rfl
    · simpa only [Complex.reCLM_apply, smul_eq_mul] using halg.symm
  apply hd.congr_of_eventuallyEq
  filter_upwards [(Complex.continuous_im.continuousAt.comp hq.continuousAt).eventually
    (Ioi_mem_nhds hz)] with s hs
  simp only [correctedPotential, upperFold_eq (le_of_lt hs)]

end CatalanCore.Uniform.Decay.Machine.RH




