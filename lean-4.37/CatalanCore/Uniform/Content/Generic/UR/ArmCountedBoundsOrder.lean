module

public import CatalanCore.Uniform.Content.Generic.UR.ArmCountedWindowRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmClassNativeWindows

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- Every strict counted window has ordered physical bounds, including
windows with no retained residue at the prime under consideration. -/
theorem armClass_counted_bounds_mono (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (u : ℕ) (x : ℚ) (hM : M.Covers D.shifts) (hx : 0 < x)
    {i : LownerFormulaIndex} (hr : ArmClassCutRead (lownerArmClass D M u) x i)
    {w : LownerFormulaWindow} (hw : w ∈ i.groups.windows) :
    (armCountedWindowBounds i w).lower ≤ (armCountedWindowBounds i w).upper := by
  let a := lownerArmClass D M u
  let s₀ : LownerCutSource := ⟨0, 0, 1⟩
  let s₁ : LownerCutSource := ⟨1, 0, a.upper⟩
  have hm₀ : s₀ ∈ a.cuts := by simp [s₀, LownerArmClass.cuts]
  have hm₁ : s₁ ∈ a.cuts := by simp [s₁, LownerArmClass.cuts]
  let q₀ := (1 : ℚ) / x
  let q₁ := a.upper / x
  have f₀ : i.floors[0]?.getD 0 = ⌊q₀⌋ := by
    have h := armClass_cutFloor D M u s₀ hm₀ x
    rw [← hr.floors] at h
    change i.floors[0]? = some ⌊(0 : ℚ) + 1 / x⌋ at h
    simpa only [Option.getD_some, zero_add] using congrArg (·.getD (0 : ℤ)) h
  have f₁ : i.floors[1]?.getD 0 = ⌊q₁⌋ := by
    have h := armClass_cutFloor D M u s₁ hm₁ x
    rw [← hr.floors] at h
    change i.floors[1]? = some ⌊(0 : ℚ) + a.upper / x⌋ at h
    simpa only [zero_add, Option.getD_some] using congrArg (·.getD (0 : ℤ)) h
  have hA : a.upper = 1 + 2 * armModeRankSuffix M := by
    change (lownerArmClass D M u).upper = _
    rw [LownerArmClass.upper, lownerArmClass]
    rfl
  have hq : q₀ ≤ q₁ :=
    div_le_div_of_nonneg_right (by rw [hA]; linarith [armModeRankSuffix_pos M hM]) hx.le
  have hFloor := Int.floor_mono hq
  simp only [armCountedWindowBounds, lownerWindowLabelBounds, lownerWindowLabelBound, f₀, f₁]
  apply Int.toNat_le_toNat
  obtain hlt | he := hFloor.lt_or_eq
  · cases w.cutBelow 0 <;> cases w.cutBelow 1 <;> simp_all <;> omega
  · obtain ⟨y, hyL, hyU⟩ := exists_between (armCutWindow_endpoints i.groups x w hr.ordered hw).2.2
    have hBelow (s : LownerCutSource) (hm : s ∈ a.cuts) :
        w.cutBelow s.label = true ↔ (s.cut ⌊s.slope + s.intercept / x⌋).eval x < y := by
      rw [armCutWindow_cutBelow _ x y w hr.ordered hw hyL hyU s.label]
      constructor
      · rintro ⟨g, hg, hs, hv⟩
        have hg' := (hr.labels s hm g.form).mp ⟨g, hg, rfl, hs⟩
        simpa only [hg'] using hv
      · intro hv
        obtain ⟨g, hg, hg', hs⟩ := (hr.labels s hm _).mpr rfl
        exact ⟨g, hg, hs, by rwa [hg']⟩
    have hv₀ : (s₀.cut ⌊q₀⌋).eval x = (q₀ - (⌊q₀⌋ : ℤ)) * x := by
      simpa only [s₀, q₀, zero_add] using armCut_eval_fraction s₀ x hx
    have hv₁ : (s₁.cut ⌊q₁⌋).eval x = (q₁ - (⌊q₁⌋ : ℤ)) * x := by
      simpa only [s₁, q₁, zero_add] using armCut_eval_fraction s₁ x hx
    have hVal : (s₀.cut ⌊q₀⌋).eval x ≤ (s₁.cut ⌊q₁⌋).eval x := by
      rw [hv₀, hv₁, he]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hq _) hx.le
    have hb₀ : w.cutBelow 0 = true ↔ (s₀.cut ⌊q₀⌋).eval x < y := by
      simpa only [s₀, q₀, zero_add] using hBelow s₀ hm₀
    have hb₁ : w.cutBelow 1 = true ↔ (s₁.cut ⌊q₁⌋).eval x < y := by
      simpa only [s₁, q₁, zero_add] using hBelow s₁ hm₁
    have himp : w.cutBelow 1 = true → w.cutBelow 0 = true :=
      fun h => hb₀.mpr (hVal.trans_lt (hb₁.mp h))
    rw [he]
    cases h₀ : w.cutBelow 0 <;> cases h₁ : w.cutBelow 1 <;> simp_all <;> omega

#print axioms armClass_counted_bounds_mono

end CatalanCore.Uniform.Content.Generic.UR
