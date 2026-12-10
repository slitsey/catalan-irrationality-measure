module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.PathGeometry
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial
open CatalanCore.Uniform.Decay.Machine.RH

theorem family_path_regular (t : NodeParameter) (s : unitInterval) :
    (familyData t).GPolynomial (periodPath s) ≠ 0 ∧
    ((familyData t).GPolynomial (periodPath s)).natDegree = 4 ∧
    ((familyData t).GPolynomial (periodPath s)).Separable := by
  have hreg := familyEnds_regular t
  have hs : s = 0 ∨ s = 1 ∨ 0 < (periodPath s).im := by
    by_cases h0 : s = 0
    · exact Or.inl h0
    by_cases h1 : s = 1
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr (periodPath_strict ⟨lt_of_le_of_ne s.property.1
      (fun h => h0 (Subtype.ext h.symm)), lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))⟩))
  have hn (a : ℝ) (ha : a = 0 ∨ a = 1 ∨ a = -1) : periodPath s ≠ (a : ℂ) := by
    rcases hs with rfl | rfl | hs
    · rcases ha with rfl | rfl | rfl <;> norm_num
    · rcases ha with rfl | rfl | rfl <;> norm_num
    · exact Fields.Sheets.upper_ne_real hs a
  have hd := hreg.degree (periodPath s) (by simpa using hn 0 (Or.inl rfl))
    (by simpa using hn 1 (Or.inr (Or.inl rfl))) (by simpa using hn (-1) (Or.inr (Or.inr rfl)))
  have hsep : ((familyData t).GPolynomial (periodPath s)).Separable := by
    rcases hs with rfl | rfl | hs
    · simpa using real_row_separable hreg (I := 1) (x := -3) (Or.inl rfl) (familyEnds_left_row_point t)
    · simpa using real_row_separable hreg (I := 7) (x := 3) (Or.inr rfl) (familyEnds_right_row_point t)
    · apply Fields.Sheets.upper_separable hreg hs
      intro he
      have hi := congrArg Complex.im he
      linarith [periodPath_low s,familyData_im t]
  exact ⟨hsep.ne_zero,hd,hsep⟩

theorem family_sheet_path_root (t : NodeParameter) (s : unitInterval) (k : Fin 4) :
    (familyData t).G ((familyPrepared t).y k (periodPath s)) (periodPath s) = 0 := by
  by_cases hs : s = 0 ∨ s = 1
  · rcases hs with rfl | rfl
    · have hx : (-3 : ℝ) ∈ (familyPrepared t).ends.interval 1 := by rw [familyPrepared_ends]; exact familyEnds_left_row_point t
      simpa [familyPrepared_data] using (familyPrepared t).sheets.quartic_real 1 hx (by norm_num) k
    · have hx : (3 : ℝ) ∈ (familyPrepared t).ends.interval 7 := by rw [familyPrepared_ends]; exact familyEnds_right_row_point t
      simpa [familyPrepared_data] using (familyPrepared t).sheets.quartic_real 7 hx (by norm_num) k
  · have hss : 0 < (periodPath s).im := periodPath_strict ⟨lt_of_le_of_ne s.property.1
      (fun h => hs (Or.inl (Subtype.ext h.symm))),lt_of_le_of_ne s.property.2 (fun h => hs (Or.inr (Subtype.ext h)))⟩
    simpa only [familyPrepared_data] using (familyPrepared t).sheets.quartic k (periodPath s) hss

theorem family_sheet_path_continuous (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    Continuous (fun q : unitInterval × NodeParameter => (familyPrepared q.2).y k (periodPath q.1)) := by
  let F : NodeParameter × unitInterval → ℂ[X] := fun q => (familyData q.1).GPolynomial (periodPath q.2)
  have hcoeff (i : ℕ) (_hi : i < 5) : Continuous (fun q => (F q).coeff i) := by
    have hh := (family_quartic_coefficient_continuous i).comp
      (show Continuous (fun q : NodeParameter × unitInterval => (q.1,periodPath q.2)) from
        continuous_fst.prodMk (periodPath_continuous.comp (continuous_subtypeVal.comp continuous_snd)))
    simpa only [F,Function.comp_def] using hh
  apply continuous_root_paths F hcoeff
    (fun q => (family_path_regular q.1 q.2).2.1) (fun q => (family_path_regular q.1 q.2).2.2)
    (fun q : unitInterval × NodeParameter => (familyPrepared q.2).y k (periodPath q.1))
  · intro q
    simpa only [AlgebraicData.G,F] using family_sheet_path_root q.2 q.1 k
  · rcases hk with rfl | rfl
    · simpa using family_left_zero_continuous
    · simpa using family_left_sheet_continuous
  · intro t
    apply sheet_path_continuous (familyPrepared t) (k := k)
    · rw [familyPrepared_ends]; exact familyEnds_left_row_point t
    · rw [familyPrepared_ends]; exact familyEnds_right_row_point t
end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity


