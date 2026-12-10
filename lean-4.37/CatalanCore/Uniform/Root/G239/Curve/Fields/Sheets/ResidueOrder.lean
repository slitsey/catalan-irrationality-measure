module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.UpperFields

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

theorem residue_orders {P : Parameters} {d : AlgebraicData P} {e : Ends} (h : QuarticRegular d e) :
    0 < b1 P ∧ b1 P < a3 P ∧ 0 < b2 P ∧ 0 < (P.h0 : ℝ)/P.n0 ∧ 0 < a1 P ∧ a1 P < beta P := by
  have hn : (0 : ℝ) < P.n0 := by exact_mod_cast h.n_pos
  have hb : (0 : ℝ) < P.b0 := by exact_mod_cast h.positive_parameters.1
  have hq : (0 : ℝ) < P.q0 := by exact_mod_cast h.positive_parameters.2.1
  have hh : (0 : ℝ) < P.h0 := by exact_mod_cast h.positive_parameters.2.2.1
  have hg : (0 : ℝ) ≤ P.g0 := Nat.cast_nonneg _
  have hgn : 2*(P.g0 : ℝ) < P.n0 := by exact_mod_cast h.positive_parameters.2.2.2
  refine ⟨div_pos hb hn,?_,div_pos hq hn,div_pos hh hn,?_,?_⟩
  · unfold b1 a3
    apply (div_lt_div_iff_of_pos_right hn).mpr
    linarith
  · exact div_pos (by linarith) hn
  · have he : beta P-a1 P=((P.n0 : ℝ)-2*P.g0)/P.n0 := by
      unfold beta a1 b1 b2
      field_simp [ne_of_gt hn]
      ring
    apply sub_pos.mp
    rw [he]
    exact div_pos (by linarith) hn

#print axioms residue_orders

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
