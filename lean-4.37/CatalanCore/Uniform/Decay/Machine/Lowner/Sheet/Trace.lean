module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Continuity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Primitive
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

theorem rawRealSheet_eq_coordinate (ξ η x : ℝ) : rawRealSheet ξ η x = (Primitive.w ξ η x : ℂ) := by
  have hn : ‖(x : ℂ) - ((ξ : ℂ) + (η : ℂ)*I)‖ = Primitive.R ξ η x := by
    rw [Complex.norm_def]
    unfold Primitive.R
    congr 1
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im,
      mul_re, mul_im, I_re, I_im, mul_zero, zero_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add]
    ring
  unfold rawRealSheet inverseSheet Primitive.w
  rw [hn]
  push_cast
  rfl

theorem regular_positive_coordinate (ξ η x : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hx : ∀ q ∈ charges, x ≠ q.1) : Trace.RegularReal ξ η charges (Primitive.w ξ η x) := by
  refine ⟨(Primitive.w_positive ξ η x hη).ne', ?_⟩
  intro q hq
  constructor
  · exact fun he => hx q hq (Primitive.w_injective ξ η hη he)
  · have hp := Primitive.w_positive ξ η x hη
    have hn : -(Primitive.w ξ η q.1)⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr (Primitive.w_positive ξ η q.1 hη))
    exact ne_of_gt (hn.trans hp)

theorem regular_negative_coordinate (ξ η x : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hx : ∀ q ∈ charges, x ≠ q.1) : Trace.RegularReal ξ η charges (-(Primitive.w ξ η x)⁻¹) := by
  have hw := Primitive.w_positive ξ η x hη
  refine ⟨neg_ne_zero.mpr (inv_ne_zero hw.ne'), ?_⟩
  intro q hq
  constructor
  · exact ne_of_lt ((neg_neg_of_pos (inv_pos.mpr hw)).trans (Primitive.w_positive ξ η q.1 hη))
  · intro he
    have hi := neg_injective he
    exact hx q hq (Primitive.w_injective ξ η hη (inv_injective hi))

/-- Cover boundary data pull back along the explicit physical sheet. -/
theorem real_limit_right (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hx : J < x)
    {F : ℂ → ℂ} {k : ℂ}
    (hF : Tendsto F (𝓝[upper] (Primitive.w ξ η x : ℂ)) (𝓝 k)) :
    Tendsto (fun z => F (sheet L ξ η J z)) (𝓝[upper] (x : ℂ)) (𝓝 k) := by
  have hs := sheet_tendsto_real L hη ha hJ hup hx.ne'
  rw [sheet_real_right L hη ha hJ hup hx, rawRealSheet_eq_coordinate] at hs
  exact hF.comp hs

theorem real_limit_left (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hx : x < J)
    {F : ℂ → ℂ} {k : ℂ}
    (hF : Tendsto F (𝓝[upper] (deck (Primitive.w ξ η x : ℂ))) (𝓝 k)) :
    Tendsto (fun z => F (sheet L ξ η J z)) (𝓝[upper] (x : ℂ)) (𝓝 k) := by
  have hs := sheet_tendsto_real L hη ha hJ hup hx.ne
  rw [sheet_real_left L hη ha hJ hup hx, rawRealSheet_eq_coordinate] at hs
  exact hF.comp hs

/-- The prospective raw/deck phase is the actual upper boundary phase. -/
theorem physical_phase_real_limit (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hxJ : x ≠ J)
    (charges : List (ℝ × ℝ)) (hx : ∀ q ∈ charges, x ≠ q.1) :
    Tendsto (physicalTheta L ξ η J (Trace.phase ξ η charges)) (𝓝[upper] (x : ℂ))
      (𝓝 (if J < x then Trace.phase ξ η charges (Primitive.w ξ η x : ℂ)
        else Trace.phase ξ η charges (deck (Primitive.w ξ η x : ℂ)))) := by
  rcases lt_or_gt_of_ne hxJ with hleft | hright
  · rw [if_neg (not_lt_of_gt hleft)]
    apply real_limit_left L hη ha hJ hup hleft
    have hh := Trace.phase_continuousWithinAt ξ η charges (-(Primitive.w ξ η x)⁻¹) hη
      (regular_negative_coordinate ξ η x charges hη hx)
    simpa only [deck, ofReal_neg, ofReal_inv] using hh.tendsto
  · rw [if_pos hright]
    exact real_limit_right L hη ha hJ hup hright
      (Trace.phase_continuousWithinAt ξ η charges (Primitive.w ξ η x) hη
        (regular_positive_coordinate ξ η x charges hη hx))

theorem physical_primitive_real_re_right (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hx : J < x)
    (charges : List (ℝ × ℝ)) :
    (physicalPrimitive L ξ η J (Trace.potential ξ η charges) (x : ℂ)).re = -2 * Primitive.U ξ η charges x := by
  unfold physicalPrimitive
  rw [sheet_real_right L hη ha hJ hup hx, rawRealSheet_eq_coordinate]
  rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [Trace.potential_real_re ξ η charges x hη]

theorem physical_primitive_real_re_left (L : AnalyticLeg) {ξ η J x : ℝ} (hη : 0 < η)
    (ha : L.γ 0 = (ξ : ℂ) + (η : ℂ)*I) (hJ : L.γ 1 = (J : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hx : x < J)
    (charges : List (ℝ × ℝ)) (hm : Primitive.logarithmicMoment ξ η charges = 0) :
    (physicalPrimitive L ξ η J (Trace.potential ξ η charges) (x : ℂ)).re = 2 * Primitive.U ξ η charges x := by
  unfold physicalPrimitive
  rw [sheet_real_left L hη ha hJ hup hx, rawRealSheet_eq_coordinate]
  rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [Trace.potential_deck_real_re ξ η charges x hη hm]
  ring

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physical_phase_real_limit
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.physical_primitive_real_re_left
