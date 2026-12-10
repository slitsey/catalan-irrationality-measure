module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.FamilyPath
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.FixedTransport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial MeasureTheory
open CatalanCore.Uniform.Decay.Machine.RH

theorem periodPath_ne (s : unitInterval) (a : ℝ) (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    periodPath s ≠ (a : ℂ) := by
  by_cases hs : s = 0 ∨ s = 1
  · rcases hs with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> norm_num
  · have hss : 0 < (periodPath s).im := periodPath_strict ⟨lt_of_le_of_ne s.property.1
      (fun h => hs (Or.inl (Subtype.ext h.symm))),lt_of_le_of_ne s.property.2 (fun h => hs (Or.inr (Subtype.ext h)))⟩
    exact Fields.Sheets.upper_ne_real hss a

noncomputable def periodIntegrand (t : NodeParameter) (s : ℝ) : ℂ := periodPathDeriv s *
  (correctedSheet CatalanCore.GNV.g239 (familyPrepared t).y 0 (periodPath s)-
    correctedSheet CatalanCore.GNV.g239 (familyPrepared t).y 2 (periodPath s))

theorem periodIntegrand_continuous :
    Continuous (fun q : NodeParameter × unitInterval => periodIntegrand q.1 q.2) := by
  have hc : Continuous (fun q : NodeParameter × unitInterval => periodPath q.2) :=
    periodPath_continuous.comp (continuous_subtypeVal.comp continuous_snd)
  have hsq : Continuous (fun q : NodeParameter × unitInterval => Beta.sq (periodPath q.2)) :=
    Solves.continuousOn_sq_upper.comp_continuous hc (fun q => periodPath_upper q.2)
  have hsne (q : NodeParameter × unitInterval) : Beta.sq (periodPath q.2) ≠ 0 := by
    rw [← Beta.sqUpper_eq_sq (periodPath_upper q.2)]
    exact Beta.sqUpper_ne_zero (by simpa using periodPath_ne q.2 (-1) (Or.inr (Or.inr rfl)))
      (by simpa using periodPath_ne q.2 1 (Or.inr (Or.inl rfl)))
  have hn0 (q : NodeParameter × unitInterval) : periodPath q.2 ≠ 0 := by
    simpa using periodPath_ne q.2 0 (Or.inl rfl)
  have hn1 (q : NodeParameter × unitInterval) : periodPath q.2-1 ≠ 0 := by
    exact sub_ne_zero.mpr (by simpa using periodPath_ne q.2 1 (Or.inr (Or.inl rfl)))
  have h0 := (family_sheet_path_continuous 0 (Or.inl rfl)).comp continuous_swap
  have h2 := (family_sheet_path_continuous 2 (Or.inr rfl)).comp continuous_swap
  have hd : Continuous (fun q : NodeParameter × unitInterval => periodPathDeriv q.2) := by
    unfold periodPathDeriv; fun_prop
  unfold periodIntegrand correctedSheet
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ]
  exact hd.mul ((h0.add (((continuous_const.div hsq hsne).sub
    (continuous_const.div (hc.sub continuous_const) hn1)).add
    (continuous_const.div hc hn0))).sub (h2.add continuous_const))

theorem periodIntegrand_intervalIntegrable (t : NodeParameter) :
    IntervalIntegrable (periodIntegrand t) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),continuousOn_iff_continuous_restrict]
  exact periodIntegrand_continuous.comp (continuous_const.prodMk continuous_id)

theorem period_integral_continuous : Continuous (fun t : NodeParameter => ∫ s in (0 : ℝ)..1, periodIntegrand t s) := by
  have hcompact : IsCompact (Set.univ : Set (NodeParameter × unitInterval)) := isCompact_univ
  obtain ⟨A,hA⟩ := hcompact.exists_bound_of_continuousOn periodIntegrand_continuous.continuousOn
  apply intervalIntegral.continuous_of_dominated_interval (μ := volume) (bound := fun _ => A)
  · intro t
    simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      (periodIntegrand_intervalIntegrable t).1.aestronglyMeasurable
  · intro t
    apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hss : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2⟩
    exact hA (t,⟨s,hss⟩) (Set.mem_univ _)
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    have hss : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2⟩
    have hh := periodIntegrand_continuous.comp
      (show Continuous (fun t : NodeParameter => (t,(⟨s,hss⟩ : unitInterval))) from continuous_id.prodMk continuous_const)
    simpa only [Function.comp_def] using hh

theorem family_period_continuous_proof : Continuous (fun t : NodeParameter => (familyPrepared t).period) := by
  have he (t : NodeParameter) : (familyPrepared t).period =
      regularizer CatalanCore.GNV.g239 3-regularizer CatalanCore.GNV.g239 (-3)-
        (∫ s in (0 : ℝ)..1, periodIntegrand t s).re := by
    apply period_eq_fixed_path (familyPrepared t) (a := -3) (b := 3)
      (by rw [familyPrepared_ends]; exact familyEnds_left_row_point t)
      (by rw [familyPrepared_ends]; exact familyEnds_right_row_point t)
      periodPath periodPathDeriv periodPath_continuous.continuousOn
      (fun s hs => periodPath_upper ⟨s,hs⟩) (fun s hs => periodPath_strict hs)
      (fun s hs => periodPath_deriv s) (by simpa using periodPath_zero) (by simpa using periodPath_one)
      (periodIntegrand_intervalIntegrable t)
  simpa only [he,Pi.sub_def,Function.comp_def] using continuous_const.sub (Complex.continuous_re.comp period_integral_continuous)
end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity

