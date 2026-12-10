module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.FamilyAnchor
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.PathRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial
open CatalanCore.Uniform.Decay.Machine.RH
noncomputable def periodPath (s : ℝ) : ℂ := -3+6*(s : ℂ)+Complex.I*((s : ℂ)*(1-s))
noncomputable def periodPathDeriv (s : ℝ) : ℂ := 6+Complex.I*(1-2*(s : ℂ))

theorem periodPath_continuous : Continuous periodPath := by unfold periodPath; fun_prop
@[simp] theorem periodPath_zero : periodPath 0 = -3 := by simp [periodPath]
@[simp] theorem periodPath_one : periodPath 1 = 3 := by norm_num [periodPath]
@[simp] theorem periodPath_im (s : ℝ) : (periodPath s).im = s*(1-s) := by simp [periodPath,mul_comm]
theorem periodPath_upper (s : unitInterval) : 0 ≤ (periodPath s).im := by
  rw [periodPath_im]; exact mul_nonneg s.property.1 (sub_nonneg.mpr s.property.2)
theorem periodPath_strict {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < (periodPath s).im := by
  rw [periodPath_im]; exact mul_pos hs.1 (sub_pos.mpr hs.2)
theorem periodPath_low (s : unitInterval) : (periodPath s).im < 11/20 := by
  rw [periodPath_im]; nlinarith [sq_nonneg ((s : ℝ)-1/2)]
theorem periodPath_deriv (s : ℝ) : HasDerivAt periodPath (periodPathDeriv s) s := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have hh := ((hasDerivAt_const s (-3 : ℂ)).add (hc.const_mul 6)).add
    ((hc.mul ((hasDerivAt_const s (1 : ℂ)).sub hc)).const_mul Complex.I)
  unfold periodPath periodPathDeriv
  convert hh using 1 <;> simp only [Pi.add_def,Pi.sub_def,Pi.mul_def] <;> first | (funext v; ring) | ring

theorem family_left_zero_continuous : Continuous (fun t : NodeParameter => (familyPrepared t).y 0 (-3)) := by
  have he (t : NodeParameter) : (familyPrepared t).y 0 (-3) = star ((familyPrepared t).y 2 (-3)) := by
    have hx : (-3 : ℝ) ∈ (familyPrepared t).ends.interval 1 := by
      rw [familyPrepared_ends]; exact familyEnds_left_row_point t
    have hh := ((familyPrepared t).sheets.y_real 1 (-3) hx (by norm_num) 2).2
    simpa [Ends.sheet] using hh.symm
  simpa only [he,Pi.star_def] using family_left_sheet_continuous.star

theorem sheet_path_continuous (S : PreparedCurve CatalanCore.GNV.g239)
    (ha : (-3 : ℝ) ∈ S.ends.interval 1) (hb : (3 : ℝ) ∈ S.ends.interval 7) (k : Fin 4) :
    Continuous (fun s : unitInterval => S.y k (periodPath s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hc : Continuous (fun s : unitInterval => periodPath s) := periodPath_continuous.comp continuous_subtypeVal
  by_cases hs : s = 0 ∨ s = 1
  · have hreal {q : unitInterval} {x : ℝ} {I : Fin 9} (heq : periodPath q = (x : ℂ))
        (hx : x ∈ S.ends.interval I) (hx0 : x ≠ 0) :
        ContinuousAt (fun s : unitInterval => S.y k (periodPath s)) q := by
      obtain ⟨F,hF,he⟩ := (S.sheets.y_real I x hx hx0 k).1
      have hFc : ContinuousAt F (periodPath q) := by rw [heq]; exact hF.continuousAt
      have ht := (hc.tendsto q).eventually (by rw [heq]; exact he)
      apply (hFc.comp (f := fun s : unitInterval => periodPath s) hc.continuousAt).congr
      filter_upwards [ht] with v hv
      exact (hv (periodPath_upper v)).symm
    rcases hs with rfl | rfl
    · exact hreal (by simp) ha (by norm_num)
    · exact hreal (by simp) hb (by norm_num)
  · have hss : (s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact lt_of_le_of_ne s.property.1 (by intro h; apply hs; left; exact Subtype.ext h.symm)
      · exact lt_of_le_of_ne s.property.2 (by intro h; apply hs; right; exact Subtype.ext h)
    exact ((S.sheets.y_holo k).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (periodPath_strict hss))).continuousAt.comp (f := fun s : unitInterval => periodPath s) hc.continuousAt
end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity



