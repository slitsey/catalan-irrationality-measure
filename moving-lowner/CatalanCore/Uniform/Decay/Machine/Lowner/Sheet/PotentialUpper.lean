module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialEndpoint
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Continuity
public import Mathlib.Topology.Separation.Regular

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem upperPotential_continuousAt_off (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) {z : ℂ}
    (hz : z ∉ L.range) (hi : 0 < z.im) :
    ContinuousAt (upperPotential L ξ η J W) z := by
  have hw := hW.differentiableAt (upper_open.mem_nhds (sheet_upper L hη ha hJ hz hi))
  have hs := sheet_differentiableAt L ξ J hη hz hi
  have hc := Complex.continuous_re.continuousAt.comp
    (f := fun z => -2 * W (sheet L ξ η J z)) (x := z)
    ((hw.comp z hs).const_mul (-2)).continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [L.isCompact_range.isClosed.isOpen_compl.mem_nhds hz] with y hy
  simp only [upperPotential, if_neg hy, physicalPrimitive, Function.comp_def]

theorem upperPotential_continuousOn_upper (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) (hWI : W I = 0)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w) (C : ClockedLift L ξ η W) :
    ContinuousOn (upperPotential L ξ η J W) upper := by
  intro z hz
  by_cases hm : z ∈ L.range
  · obtain ⟨t, ht, rfl⟩ := hm
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by intro he; simpa [he, hJ, upper] using hz)
    rcases eq_or_lt_of_le ht.1 with he | he
    · subst t
      have hw : ContinuousAt W I := (hW.differentiableAt (upper_open.mem_nhds (by simp [upper]))).continuousAt
      exact (upperPotential_continuousAt_tip L hη ha hJ hw hWI).continuousWithinAt
    · exact (upperPotential_continuousAt_arc L hη ha hJ hW hodd C ⟨he, ht1⟩ hz).continuousWithinAt
  · exact (upperPotential_continuousAt_off L hη ha hJ hW hm hz).continuousWithinAt

/-- Pull the complete real cover boundary, including removable charge points,
through the selected base sheet. -/
theorem upperPotential_continuousWithinAt_real (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {W : ℂ → ℂ} (hWb : ∀ x : ℝ, x ≠ 0 → ContinuousWithinAt W upper (x : ℂ))
    {x : ℝ} (hx : x ≠ J) :
    ContinuousWithinAt (upperPotential L ξ η J W) upper (x : ℂ) := by
  have hoff := real_not_mem_arc L hJ hup hx
  have hzero : (sheet L ξ η J (x : ℂ)).im = 0 := by
    rcases lt_or_gt_of_ne hx with hl | hr
    · rw [sheet_real_left L hη ha hJ hup hl]
      simp [deck, inv_im, (rawRealSheet_positive (ξ := ξ) hη x).2]
    · rw [sheet_real_right L hη ha hJ hup hr]
      exact (rawRealSheet_positive (ξ := ξ) hη x).2
  have hn : sheet L ξ η J (x : ℂ) ≠ 0 := inverseSheet_ne_zero hη.ne' (radical_square L ha hJ hoff)
  have he : (((sheet L ξ η J (x : ℂ)).re : ℝ) : ℂ) = sheet L ξ η J (x : ℂ) := by
    apply Complex.ext <;> simp [hzero]
  have hre : (sheet L ξ η J (x : ℂ)).re ≠ 0 := by intro h; apply hn; rw [← he, h, ofReal_zero]
  have hw := (hWb _ hre).tendsto
  rw [he] at hw
  have hh := hw.comp (sheet_tendsto_real L hη ha hJ hup hx)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (hh.const_mul (-2 : ℂ))
  have hl : Tendsto (upperPotential L ξ η J W) (𝓝[upper] (x : ℂ))
      (𝓝 (physicalPrimitive L ξ η J W (x : ℂ)).re) := by
    apply hr.congr'
    filter_upwards [nhdsWithin_le_nhds (L.isCompact_range.isClosed.isOpen_compl.mem_nhds hoff)] with z hz
    simp only [upperPotential, if_neg hz, physicalPrimitive, Function.comp_def]
  simpa only [ContinuousWithinAt, upperPotential, if_neg hoff] using hl

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperPotential_continuousOn_upper
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperPotential_continuousWithinAt_real
