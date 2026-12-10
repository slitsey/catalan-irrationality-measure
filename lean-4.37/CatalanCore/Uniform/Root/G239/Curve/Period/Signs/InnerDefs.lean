module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.Defs
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
noncomputable def nodeParameterPosition (t : NodeParameter) : ℝ :=
  (t.val-(nodeParameterMiddle : ℝ))*(nodeListScale : ℝ)/(nodeListDelta : ℝ)
noncomputable def nodeParameterInnerLeft : NodeParameter :=
  ⟨(3*(nodeParameterLo : ℝ)+(nodeParameterHi : ℝ))/4,by
    have ho : (nodeParameterLo : ℝ) ≤ (nodeParameterHi : ℝ) := by exact_mod_cast nodeParameter_order
    constructor <;> linarith⟩
noncomputable def nodeParameterInnerRight : NodeParameter :=
  ⟨((nodeParameterLo : ℝ)+3*(nodeParameterHi : ℝ))/4,by
    have ho : (nodeParameterLo : ℝ) ≤ (nodeParameterHi : ℝ) := by exact_mod_cast nodeParameter_order
    constructor <;> linarith⟩
theorem nodeParameterInner_order : nodeParameterInnerLeft ≤ nodeParameterInnerRight := by
  change (3*(nodeParameterLo : ℝ)+(nodeParameterHi : ℝ))/4 ≤
    ((nodeParameterLo : ℝ)+3*(nodeParameterHi : ℝ))/4
  have ho : (nodeParameterLo : ℝ) ≤ (nodeParameterHi : ℝ) := by exact_mod_cast nodeParameter_order
  linarith

theorem nodeParameterPosition_monotone : Monotone nodeParameterPosition := by
  intro a b hab
  have hs : (0 : ℝ) ≤ nodeListScale := by exact_mod_cast nodeScale_pos.le
  have hd : (0 : ℝ) ≤ nodeListDelta := by exact_mod_cast nodeDelta_pos.le
  have habR : (a : ℝ) ≤ (b : ℝ) := hab
  unfold nodeParameterPosition
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right habR _) hs) hd

theorem nodeParameterPosition_innerLeft : nodeParameterPosition nodeParameterInnerLeft = -1/2 := by
  have hs : (nodeListScale : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt nodeScale_pos
  have hd : (nodeListDelta : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt nodeDelta_pos
  unfold nodeParameterPosition nodeParameterInnerLeft nodeParameterLo nodeParameterHi nodeParameterMiddle
  push_cast
  field_simp [hs,hd] <;> ring

theorem nodeParameterPosition_innerRight : nodeParameterPosition nodeParameterInnerRight = 1/2 := by
  have hs : (nodeListScale : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt nodeScale_pos
  have hd : (nodeListDelta : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt nodeDelta_pos
  unfold nodeParameterPosition nodeParameterInnerRight nodeParameterLo nodeParameterHi nodeParameterMiddle
  push_cast
  field_simp [hs,hd] <;> ring

theorem nodeParameterPosition_inner_bound (t : NodeParameter)
    (hl : nodeParameterInnerLeft ≤ t) (hr : t ≤ nodeParameterInnerRight) :
    |nodeParameterPosition t| ≤ 1/2 := by
  have ha := nodeParameterPosition_monotone hl
  have hb := nodeParameterPosition_monotone hr
  rw [nodeParameterPosition_innerLeft] at ha
  rw [nodeParameterPosition_innerRight] at hb
  exact abs_le.mpr ⟨by linarith,hb⟩
end CatalanCore.Uniform.Root.G239.Curve
