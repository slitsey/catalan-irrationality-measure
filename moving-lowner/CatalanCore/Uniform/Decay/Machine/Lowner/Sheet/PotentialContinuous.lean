module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialUpper

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem upperPotential_continuousOn_closedUpper (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) (hWI : W I = 0)
    (hodd : ∀ w ∈ upper, W (deck w) = -W w) (C : ClockedLift L ξ η W)
    (hWb : ∀ x : ℝ, x ≠ 0 → ContinuousWithinAt W upper (x : ℂ))
    (hWj : (W (rawRealSheet ξ η J)).re = 0)
    (hWd : (W (deck (rawRealSheet ξ η J))).re = 0) :
    ContinuousOn (upperPotential L ξ η J W) {z : ℂ | 0 ≤ z.im} := by
  have hb (z : ℂ) (hz : z.im = 0) (hn : z ≠ 0) : ContinuousWithinAt W upper z := by
    have he : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hz]
    have hr : z.re ≠ 0 := by intro h; apply hn; rw [← he, h, ofReal_zero]
    have hh := hWb z.re hr
    rw [he] at hh
    exact hh
  have hjp := rawRealSheet_positive (ξ := ξ) hη J
  have hjn : rawRealSheet ξ η J ≠ 0 := by intro he; simpa [he] using hjp.1
  have hdn : deck (rawRealSheet ξ η J) ≠ 0 := by simp [deck, hjn]
  have hdi : (deck (rawRealSheet ξ η J)).im = 0 := by simp [deck, inv_im, hjp.2]
  have hlimJ := upperPotential_continuousWithinAt_endpoint L hη ha hJ
    (hb _ hjp.2 hjn).tendsto (hb _ hdi hdn).tendsto hWj hWd
  have hall : ∀ z ∈ closure upper, ContinuousWithinAt (upperPotential L ξ η J W) upper z := by
    intro z hz
    have hi : 0 ≤ z.im := by simpa only [upper, Complex.closure_setOfPred_lt_im, mem_setOf_eq] using hz
    rcases eq_or_lt_of_le hi with he | he
    · have hzreal : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [← he]
      rw [← hzreal]
      by_cases hj : z.re = J
      · simpa only [hj] using hlimJ
      · exact upperPotential_continuousWithinAt_real L hη ha hJ hup hWb hj
    · exact upperPotential_continuousOn_upper L hη ha hJ hW hWI hodd C z he
  have hc : ContinuousOn (upperPotential L ξ η J W) (closure upper) :=
    continuousOn_closure_inter_setOf.mono (fun z hz => ⟨hz, hall z hz⟩)
  simpa only [upper, Complex.closure_setOfPred_lt_im] using hc

noncomputable def foldUpper (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩
noncomputable def reflectedPotential (L : AnalyticLeg) (ξ η J : ℝ) (W : ℂ → ℂ) : ℂ → ℝ :=
  fun z => upperPotential L ξ η J W (foldUpper z)

theorem foldUpper_continuous : Continuous foldUpper := by
  have he : foldUpper = (fun z : ℂ => (z.re : ℂ) + ((|z.im| : ℝ) : ℂ)*I) := by
    funext z
    apply Complex.ext <;> simp [foldUpper]
  rw [he]
  fun_prop

theorem foldUpper_eq {z : ℂ} (hz : 0 ≤ z.im) : foldUpper z = z := by
  apply Complex.ext <;> simp [foldUpper, abs_of_nonneg hz]

theorem reflectedPotential_continuous (L : AnalyticLeg) (ξ η J : ℝ) (W : ℂ → ℂ)
    (hc : ContinuousOn (upperPotential L ξ η J W) {z : ℂ | 0 ≤ z.im}) :
    Continuous (reflectedPotential L ξ η J W) := by
  change Continuous ((upperPotential L ξ η J W) ∘ foldUpper)
  exact hc.comp_continuous foldUpper_continuous (fun z => (show 0 ≤ (foldUpper z).im from abs_nonneg z.im))

theorem reflectedPotential_reflection (L : AnalyticLeg) (ξ η J : ℝ) (W : ℂ → ℂ) (z : ℂ) :
    reflectedPotential L ξ η J W ((starRingEnd ℂ) z) = reflectedPotential L ξ η J W z := by
  unfold reflectedPotential foldUpper
  simp

theorem reflectedPotential_eq_upper (L : AnalyticLeg) (ξ η J : ℝ) (W : ℂ → ℂ)
    {z : ℂ} (hz : 0 ≤ z.im) : reflectedPotential L ξ η J W z = upperPotential L ξ η J W z := by
  unfold reflectedPotential
  rw [foldUpper_eq hz]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.upperPotential_continuousOn_closedUpper
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.reflectedPotential_continuous
