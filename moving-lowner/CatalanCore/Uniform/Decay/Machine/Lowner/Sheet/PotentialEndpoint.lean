module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RawBranches
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialTip

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- Both inverse branches have the same zero real boundary primitive at the
junction. This suffices for continuity even where the selected sheet switches. -/
theorem upperPotential_continuousWithinAt_endpoint (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} {kp km : ℂ}
    (hWp : Tendsto W (𝓝[upper] (rawRealSheet ξ η J)) (𝓝 kp))
    (hWm : Tendsto W (𝓝[upper] (deck (rawRealSheet ξ η J))) (𝓝 km))
    (hkp : kp.re = 0) (hkm : km.re = 0) :
    ContinuousWithinAt (upperPotential L ξ η J W) upper (J : ℂ) := by
  classical
  have hr := rawBranch_tendsto_real (ξ := ξ) hη J
  have hpos := rawRealSheet_positive (ξ := ξ) hη J
  have he : (((rawRealSheet ξ η J).re : ℝ) : ℂ) = rawRealSheet ξ η J := by
    apply Complex.ext <;> simp [hpos.2]
  have hd := deck_tendsto_real hpos.1.ne'
  rw [he] at hd
  have hp := hWp.comp hr
  have hm := hWm.comp (hd.comp hr)
  let fp : ℂ → ℝ := fun z => (-2 * W (rawBranch ξ η z)).re
  let fm : ℂ → ℝ := fun z => (-2 * W (deck (rawBranch ξ η z))).re
  have hpl : Tendsto fp (𝓝[upper] (J : ℂ)) (𝓝 (0 : ℝ)) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp (hp.const_mul (-2 : ℂ))
    simpa only [fp, Function.comp_def, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hkp, mul_zero] using hh
  have hml : Tendsto fm (𝓝[upper] (J : ℂ)) (𝓝 (0 : ℝ)) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp (hm.const_mul (-2 : ℂ))
    simpa only [fm, Function.comp_def, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hkm, mul_zero] using hh
  have hl : Tendsto (upperPotential L ξ η J W) (𝓝[upper] (J : ℂ)) (𝓝 (0 : ℝ)) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℝ)) (𝓝[upper] (J : ℂ)) (𝓝 0)).if'
      (p := fun z => z ∈ L.range) (hpl.if' (p := fun z => sheet L ξ η J z = rawBranch ξ η z) hml)
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    unfold upperPotential
    split_ifs with hmem heq
    · rfl
    · unfold physicalPrimitive fp
      rw [heq]
    · obtain heq | heq := sheet_eq_raw_or_deck L hη ha hJ hmem hz
      · exact False.elim (‹¬sheet L ξ η J z = rawBranch ξ η z› heq)
      · unfold physicalPrimitive fm
        rw [heq]
  have hv : upperPotential L ξ η J W (J : ℂ) = 0 := by
    unfold upperPotential
    exact if_pos ⟨1, by norm_num, by simpa using hJ⟩
  simpa only [ContinuousWithinAt, hv] using hl

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperPotential_continuousWithinAt_endpoint
