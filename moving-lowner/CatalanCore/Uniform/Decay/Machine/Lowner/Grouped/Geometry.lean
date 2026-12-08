module
public import CatalanCore.Uniform.Decay.Machine.Lowner.KeptOffsets
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupedResidues
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class

/-- Push the helper a bounded number of lattice steps away from the crossing.
This gives a fixed contour gap even when the crossing nearly meets a helper coset. -/
noncomputable def helperInteger (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) : ℤ :=
  -(q.2.1 : ℤ) + if (groupedResidueCenter D q).re < x then -3 else 3

noncomputable def helperCoordinate (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) : ℚ :=
  (helperInteger D x q : ℚ) + keptOffset D (groupedResidueHelper D q)

noncomputable def helperPoint (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) : ℂ :=
  (helperCoordinate D x q : ℂ)

theorem residueCenter_re (D : ClassDRationalDesign) (q : GroupedResidueLabel D) :
    (groupedResidueCenter D q).re = -(q.2.1 : ℝ) - ((D.pole q.1.val).offset : ℝ) := by
  simp only [groupedResidueCenter, Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  norm_cast
theorem helper_displacement (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) :
    ‖groupedResidueCenter D q - helperPoint D x q‖ ≤ 5 := by
  have ho := keptOffset_range D (groupedResidueHelper D q)
  have hoR : (1 / 2 : ℝ) ≤ (keptOffset D (groupedResidueHelper D q) : ℝ) ∧
      (keptOffset D (groupedResidueHelper D q) : ℝ) < 1 := by
    constructor
    · have h : (((1 / 2 : ℚ) : ℝ)) ≤ (keptOffset D (groupedResidueHelper D q) : ℝ) := Rat.cast_le.mpr ho.1
      norm_num at h
      exact h
    · exact_mod_cast ho.2
  have ha : (0 : ℝ) < ((D.pole q.1.val).offset : ℝ) := by exact_mod_cast (D.pole q.1.val).offset_pos
  have hb : ((D.pole q.1.val).offset : ℝ) ≤ 1 := by exact_mod_cast (D.pole q.1.val).offset_le
  have hreal : groupedResidueCenter D q - helperPoint D x q =
      (((groupedResidueCenter D q).re - (helperCoordinate D x q : ℝ) : ℝ) : ℂ) := by
    rw [residueCenter_re]
    unfold groupedResidueCenter helperPoint
    push_cast
    rfl
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_le]
  unfold helperCoordinate helperInteger
  split_ifs <;> push_cast <;> simp only [residueCenter_re] <;> constructor <;> linarith [hoR.1, hoR.2]

theorem helper_crossing_gap (D : ClassDRationalDesign) (x : ℝ) (q : GroupedResidueLabel D) :
    1 ≤ |(helperCoordinate D x q : ℝ) - x| := by
  have ho := keptOffset_range D (groupedResidueHelper D q)
  have hoR : (1 / 2 : ℝ) ≤ (keptOffset D (groupedResidueHelper D q) : ℝ) ∧
      (keptOffset D (groupedResidueHelper D q) : ℝ) < 1 := by
    constructor
    · have h : (((1 / 2 : ℚ) : ℝ)) ≤ (keptOffset D (groupedResidueHelper D q) : ℝ) := Rat.cast_le.mpr ho.1
      norm_num at h
      exact h
    · exact_mod_cast ho.2
  have ha : (0 : ℝ) < ((D.pole q.1.val).offset : ℝ) := by exact_mod_cast (D.pole q.1.val).offset_pos
  have hb : ((D.pole q.1.val).offset : ℝ) ≤ 1 := by exact_mod_cast (D.pole q.1.val).offset_le
  unfold helperCoordinate helperInteger
  split_ifs with h
  · apply (neg_le_abs _).trans' ?_
    push_cast
    simp only [residueCenter_re] at h
    linarith [hoR.1, hoR.2]
  · apply (le_abs_self _).trans' ?_
    push_cast
    simp only [residueCenter_re] at h
    linarith [hoR.1, hoR.2]

end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped



