module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryAssembly
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.Proof
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.Proof
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Proof
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Proof

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology CatalanMeasure.Parametric CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH

/-! The sheets of the curve. Generic statements have no design constants. -/

theorem quartic_sheets {P : Parameters} (d : AlgebraicData P) (e : Ends)
    (h : QuarticRegular d e) : ∃ y, SheetFields P d e y := by
  obtain ⟨y,hy⟩ := Fields.Sheets.exists_marked_upper d e h
  exact ⟨_,Fields.Sheets.sheet_fields_of_upper_fields h hy⟩

#print axioms quartic_sheets

theorem quartic_ends {P : Parameters} (d : AlgebraicData P) (e : Ends)
    (h : QuarticRegular d e) (y : Fin 4 → ℂ → ℂ) (hy : SheetFields P d e y) :
    EndFields P e y := by
  exact EndsProof.quartic_end_fields d e h y hy

theorem quartic_signs {P : Parameters} (d : AlgebraicData P) (e : Ends)
    (h : QuarticRegular d e) (y : Fin 4 → ℂ → ℂ) (hy : SheetFields P d e y) :
    SignFields P e y := by
  exact quartic_signs_of_ends h hy (quartic_ends d e h y hy)

#print axioms quartic_signs

theorem quartic_integrals {P : Parameters} (d : AlgebraicData P) (e : Ends)
    (h : QuarticRegular d e) (y : Fin 4 → ℂ → ℂ) (hy : SheetFields P d e y)
    (he : EndFields P e y) : ∃ g l, IntegralFields P e y g l := by
  exact quartic_integrals_proof h hy he

#print axioms quartic_integrals

theorem exists_prepared {P : Parameters} (d : AlgebraicData P) (e : Ends)
    (h : QuarticRegular d e) : ∃ S : PreparedCurve P, S.data=d ∧ S.ends=e := by
  obtain ⟨y,hy⟩ := quartic_sheets d e h
  have he := quartic_ends d e h y hy
  have hs := quartic_signs d e h y hy
  obtain ⟨g,l,hi⟩ := quartic_integrals d e h y hy he
  exact ⟨{
    data := d
    ends := e
    y := y
    g := g
    l := l
    regular := h
    sheets := hy
    signs := hs
    localEnds := he
    integrals := hi
  },rfl,rfl⟩

noncomputable def familyPrepared (t : NodeParameter) : PreparedCurve g239 :=
  Classical.choose (exists_prepared (familyData t) (familyEnds t) (familyEnds_regular t))

theorem familyPrepared_data (t : NodeParameter) : (familyPrepared t).data=familyData t :=
  (Classical.choose_spec (exists_prepared (familyData t) (familyEnds t) (familyEnds_regular t))).1

noncomputable def curveOfPrepared {P : Parameters} (S : PreparedCurve P) (hperiod : S.period=0) :
    CatalanCore.Uniform.Decay.Machine.RH.Curve P where
  toEnds := S.ends
  y := S.y
  g := S.g
  l := S.l
  y_holo := S.sheets.y_holo
  y_real := S.sheets.y_real
  row_band := S.signs.row_band
  col_band := S.signs.col_band
  saturated := S.signs.saturated
  gap_left := S.signs.gap_left
  gap_one := S.signs.gap_one
  gap_right := S.signs.gap_right
  col_left := S.signs.col_left
  col_right := S.signs.col_right
  end_uL := S.localEnds.end_uL
  end_cb := S.localEnds.end_cb
  end_s₁ := S.localEnds.end_s₁
  end_s₂ := S.localEnds.end_s₂
  end_m₁ := S.localEnds.end_m₁
  end_m₂ := S.localEnds.end_m₂
  end_neg_one := S.localEnds.end_neg_one
  end_zero := S.localEnds.end_zero
  end_one := S.localEnds.end_one
  g_cont := S.integrals.g_cont
  g_deriv := S.integrals.g_deriv
  g_infty := S.integrals.g_infty
  g_sum := S.integrals.g_sum
  g_cb := S.integrals.g_cb
  g_col := S.integrals.g_col
  g_row := by
    intro x hx
    rcases hx with rfl | rfl
    · exact S.integrals.g_row_left
    · exact neg_eq_zero.mp hperiod

end CatalanCore.Uniform.Root.G239.Curve



