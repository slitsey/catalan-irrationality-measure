module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.UpperRoot
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.FamilyRowPoints
public import CatalanCore.Uniform.Root.G239.Curve.Fields
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Basic
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial
open CatalanCore.Uniform.Decay.Machine.RH

theorem real_row_not_branch {P : CatalanMeasure.Parametric.Parameters} {d : AlgebraicData P}
    {e : Ends} (h : QuarticRegular d e) {I : Fin 9} (hI : I = 1 ∨ I = 7)
    {x : ℝ} (hx : x ∈ e.interval I) : ¬ IsBranchValue d (x : ℂ) := by
  obtain ⟨hu,hc,hc0,hs,hs12,hs21,hm,hm12⟩ := e.order
  have hxpos : x < -1 ∨ 1 < x := by
    rcases hI with rfl | rfl
    · exact Or.inl hx.2
    · exact Or.inr (lt_trans hm hx.1)
  have hn0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by rcases hxpos with hh | hh <;> linarith : x ≠ 0)
  have hn1 : (x : ℂ) ≠ 1 := by exact_mod_cast (by rcases hxpos with hh | hh <;> linarith : x ≠ 1)
  have hnm : (x : ℂ) ≠ -1 := by exact_mod_cast (by rcases hxpos with hh | hh <;> linarith : x ≠ -1)
  intro hb
  have hb := (h.branch_locus x hn0 hn1 hnm).mp hb
  have hw : (x : ℂ) ≠ d.w := by intro he; have := congrArg Complex.im he; simp at this; linarith [h.w_im]
  have hsw : (x : ℂ) ≠ star d.w := by intro he; have := congrArg Complex.im he; simp at this; linarith [h.w_im]
  rcases hb with he | he | he | he | he | he | he | he | he
  all_goals first | exact hw he | exact hsw he |
    (have hre := congrArg Complex.re he
     simp only [Complex.ofReal_re] at hre
     rcases hI with rfl | rfl <;> change _ < x ∧ x < _ at hx <;> linarith [h.ca_between.1,h.ca_between.2])

theorem real_row_separable {P : CatalanMeasure.Parametric.Parameters} {d : AlgebraicData P}
    {e : Ends} (h : QuarticRegular d e) {I : Fin 9} (hI : I = 1 ∨ I = 7)
    {x : ℝ} (hx : x ∈ e.interval I) : (d.GPolynomial x).Separable := by
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ) _ _).mpr
  intro w
  simp only [Polynomial.coe_aeval_eq_eval]
  by_cases hr : d.G w x = 0
  · exact Or.inr (fun hd => real_row_not_branch h (I := I) hI hx ⟨w,hr,hd⟩)
  · exact Or.inl hr

theorem familyPrepared_ends (t : NodeParameter) : (familyPrepared t).ends = familyEnds t :=
  (Classical.choose_spec (exists_prepared (familyData t) (familyEnds t) (familyEnds_regular t))).2

theorem family_left_sheet_continuous : Continuous (fun t : NodeParameter => (familyPrepared t).y 2 (-3)) := by
  let F : NodeParameter → ℂ[X] := fun t => (familyData t).GPolynomial (-3)
  have hx (t : NodeParameter) : (-3 : ℝ) ∈ (familyPrepared t).ends.interval 1 := by
    rw [familyPrepared_ends]
    exact familyEnds_left_row_point t
  have hreg (t : NodeParameter) : QuarticRegular (familyData t) (familyEnds t) := familyEnds_regular t
  have hdeg : ∀ t, (F t).natDegree = 4 := fun t => (hreg t).degree (-3) (by norm_num) (by norm_num) (by norm_num)
  have hsep : ∀ t, (F t).Separable := by
    intro t
    have hx' : (-3 : ℝ) ∈ (familyEnds t).interval 1 := by
      change (familyEnds t).uL < -3 ∧ (-3 : ℝ) < -1
      exact familyEnds_left_row_point t
    have hh := real_row_separable (hreg t) (I := 1) (x := -3) (Or.inl rfl) hx'
    simpa only [Complex.ofReal_neg,Complex.ofReal_ofNat] using hh
  have hroot (t : NodeParameter) : (F t).eval ((familyPrepared t).y 2 (-3)) = 0 := by
    have hh := (familyPrepared t).sheets.quartic_real 1 (hx t) (by norm_num) 2
    rw [familyPrepared_data] at hh
    simpa only [AlgebraicData.G,F,Complex.ofReal_neg,Complex.ofReal_ofNat] using hh
  have him (t : NodeParameter) : 0 < ((familyPrepared t).y 2 (-3)).im := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_ofNat] using (familyPrepared t).signs.row_band (-3) (Or.inl (hx t))
  have hcoeff (i : ℕ) (_hi : i < 5) : Continuous (fun t : NodeParameter => (F t).coeff i) := by
    have hh := (family_quartic_coefficient_continuous i).comp
      (show Continuous (fun t : NodeParameter => (t,(-3 : ℂ))) from continuous_id.prodMk continuous_const)
    simpa only [F,Function.comp_def] using hh
  apply continuous_selected_upper_root F hcoeff hdeg hsep (fun t : NodeParameter => (familyPrepared t).y 2 (-3)) hroot him
  intro t u v hu hv hui hvi
  apply quartic_unique_upper_root (F t) (hsep t).ne_zero (by rw [hdeg]) _ _ hu hv hui hvi
  ·
    intro w hw
    have hh := Fields.Sheets.quartic_conjugation (familyData t) w (-3)
    simpa only [AlgebraicData.G,F,star_zero,map_zero,show star (-3 : ℂ) = (-3 : ℂ) by simp] using hh.symm.trans (congrArg star hw)
  ·
    have hn := (hreg t).real_root_counts 1 (-3) (familyEnds_left_row_point t) (by norm_num)
      (by have := (hreg t).ca_between.1; have := (familyEnds t).order.2.2.2.1; linarith)
    have hn' : Set.ncard {y : ℝ | (familyData t).G y (-3) = 0} = 2 := by
      simpa using hn
    have hnpos : 0 < Set.ncard {y : ℝ | (familyData t).G y (-3) = 0} := by rw [hn']; norm_num
    obtain ⟨a,ha⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos hnpos)).mp hnpos
    exact ⟨a,by simpa only [AlgebraicData.G,F,Set.mem_setOf_eq] using ha⟩
end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity









