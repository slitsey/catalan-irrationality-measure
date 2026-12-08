module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PotentialDerivative
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseJump

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- Along a connected off-arc path the sheet cannot switch between the two
nonzero W values. Opposite real signs therefore force a positive physical value. -/
theorem positive_endpoint_of_two_sheet_path (L : AnalyticLeg) {ξ η J : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W upper) (hodd : ∀ w ∈ upper, W (deck w) = -W w)
    {a b : ℝ} (hab : a ≤ b) {z v : ℝ → ℂ}
    (hz : ContinuousOn z (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hzu : ∀ s ∈ Icc a b, 0 < (z s).im) (hzoff : ∀ s ∈ Icc a b, z s ∉ L.range)
    (hvu : ∀ s ∈ Icc a b, 0 < (v s).im)
    (hproj : ∀ s ∈ Icc a b, projection ξ η (v s) = z s)
    (hne : ∀ s ∈ Icc a b, W (v s) ≠ 0)
    (hneg : (W (v a)).re < 0) (hpos : 0 < (W (v b)).re) :
    0 < reflectedPotential L ξ η J W (z a) ∨ 0 < reflectedPotential L ξ η J W (z b) := by
  have haI : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hbI : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hcases (s : ℝ) (hs : s ∈ Icc a b) :
      sheet L ξ η J (z s) = v s ∨ sheet L ξ η J (z s) = deck (v s) :=
    projection_fiber hη.ne' (sheet_upper L hη ha hJ (hzoff s hs) (hzu s hs)) (hvu s hs)
      ((sheet_projection L hη.ne' ha hJ (hzoff s hs)).trans (hproj s hs).symm)
  let f : ℝ → ℝ := fun s => (W (sheet L ξ η J (z s)) / W (v s)).re
  have hnum : ContinuousOn (fun s => W (sheet L ξ η J (z s))) (Icc a b) := by
    intro s hs
    have hd := (hW.differentiableAt (upper_open.mem_nhds (sheet_upper L hη ha hJ (hzoff s hs) (hzu s hs)))).comp
      (z s) (sheet_differentiableAt L ξ J hη (hzoff s hs) (hzu s hs))
    exact hd.continuousAt.comp_continuousWithinAt (hz s hs)
  have hden : ContinuousOn (fun s => W (v s)) (Icc a b) := hW.continuousOn.comp hv hvu
  have hf : ContinuousOn f (Icc a b) := Complex.continuous_re.comp_continuousOn (hnum.div hden hne)
  have hfnz : ∀ s ∈ Icc a b, f s ≠ 0 := by
    intro s hs
    rcases hcases s hs with he | he
    · dsimp [f]; rw [he]; simp [hne s hs]
    · dsimp [f]; rw [he,hodd _ (hvu s hs)]; simp [hne s hs]
  have hc := isPreconnected_Icc.image f hf
  rcases hcases a haI with he | he
  · left
    rw [reflectedPotential_eq_primitive L ξ η J W (hzu a haI).le (hzoff a haI)]
    unfold physicalPrimitive
    rw [he, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith
  · rcases hcases b hbI with hb | hb
    · have hfa : f a = -1 := by dsimp [f]; rw [he,hodd _ (hvu a haI)]; simp [hne a haI]
      have hfb : f b = 1 := by dsimp [f]; rw [hb]; simp [hne b hbI]
      have hh : (0 : ℝ) ∈ f '' Icc a b := hc.ordConnected.out
        (show f a ∈ f '' Icc a b from ⟨a,haI,rfl⟩)
        (show f b ∈ f '' Icc a b from ⟨b,hbI,rfl⟩) (by rw [hfa,hfb]; constructor <;> norm_num)
      obtain ⟨s,hs,he⟩ := hh
      exact False.elim (hfnz s hs he)
    · right
      rw [reflectedPotential_eq_primitive L ξ η J W (hzu b hbI).le (hzoff b hbI)]
      unfold physicalPrimitive
      rw [hb,hodd _ (hvu b hbI),show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num]
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re]
      linarith

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.positive_endpoint_of_two_sheet_path
