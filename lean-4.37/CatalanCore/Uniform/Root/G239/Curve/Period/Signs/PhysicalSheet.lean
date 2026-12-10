module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.Labels
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.PathSheets
public import CatalanCore.Uniform.Root.G239.Curve.Sheet
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric

theorem high_path_sheet_root {P : Parameters} (S : PreparedCurve P)
    (ha : (-3 : ℝ)∈S.ends.interval 1) (hb : (3 : ℝ)∈S.ends.interval 7)
    (k : Fin 4) (s : unitInterval) : S.data.G (S.y k (highPath s)) (highPath s)=0 := by
  by_cases h0 : s=0
  · subst s
    simpa using S.sheets.quartic_real 1 ha (by norm_num : (-3 : ℝ)≠0) k
  by_cases h1 : s=1
  · subst s
    simpa using S.sheets.quartic_real 7 hb (by norm_num : (3 : ℝ)≠0) k
  apply S.sheets.quartic k
  apply highPath_strict
  constructor
  · exact lt_of_le_of_ne s.property.1 (fun h => h0 (Subtype.ext h.symm))
  · exact lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))

theorem corrected_root_sheet_bound {P : Parameters} (S : PreparedCurve P)
    (ha : (-3 : ℝ)∈S.ends.interval 1) (hb : (3 : ℝ)∈S.ends.interval 7)
    (U : ℝ → ℂ) (hU : Continuous U) (f : unitInterval → ℂ) (hf : Continuous f)
    (hroot : ∀ s : unitInterval, S.data.G (f s) (highPath s)=0)
    (herr : ∀ s : unitInterval, ‖f s-U s‖≤1/20000000000)
    (huniq : ∀ (s : unitInterval) (z : ℂ), S.data.G z (highPath s)=0 →
      ‖z-U s‖≤1/10000000000 → z=f s)
    (positive : Bool)
    (hanchor : (1 : ℝ)/100 ≤ if positive then (U 0).im else -(U 0).im) :
    ∀ s∈Icc (0 : ℝ) 1,
      ‖S.y (if positive then 2 else 0) (highPath s)-U s‖≤1/20000000000 := by
  let k : Fin 4 := if positive then 2 else 0
  have hc : Continuous (fun s : unitInterval => S.y k (highPath s)) :=
    sheet_on_upper_path_continuous S ha hb highPath highPath_continuous
      (fun _ hs => highPath_upper hs) (fun _ hs => highPath_strict hs) (by simp) (by simp) k
  have hstart : S.y k (highPath (0 : unitInterval))=f 0 := by
    have he := (Complex.abs_im_le_norm (f 0-U 0)).trans (herr 0)
    rw [Complex.sub_im] at he
    have he' := abs_le.mp he
    have hz : S.data.G (f 0) ((-3 : ℝ) : ℂ)=0 := by simpa using hroot 0
    cases positive
    · have hi : (f 0).im<0 := by simp only [Bool.false_eq_true,ite_false] at hanchor; linarith
      simpa [k] using (left_band_lower_label S ha hz hi).symm
    · have hi : 0<(f 0).im := by simp only [ite_true] at hanchor; linarith
      simpa [k] using (left_band_upper_label S ha hz hi).symm
  letI : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have he := sheet_eq_of_one_point (fun (s : unitInterval) z => S.data.G z (highPath s))
    (fun s : unitInterval => U s) f (fun s : unitInterval => S.y k (highPath s))
    (1/10000000000) 0 (hU.comp continuous_subtypeVal) hf hc
    (fun s => lt_of_le_of_lt (herr s) (by norm_num))
    (high_path_sheet_root S ha hb k) huniq hstart
  intro s hs
  change ‖S.y k (highPath (⟨s,hs⟩ : unitInterval))-U s‖≤_
  rw [he ⟨s,hs⟩]
  exact herr ⟨s,hs⟩
#print axioms corrected_root_sheet_bound
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
