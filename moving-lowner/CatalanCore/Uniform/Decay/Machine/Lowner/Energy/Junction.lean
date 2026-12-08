module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Log
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open Set
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

noncomputable def row2Charges : List (ℝ × ℝ) :=
  [(-(g : ℝ),-1),(0,-2),(1,1/2),((e : ℝ),1/2)]

noncomputable def row2U (w : Values) : ℝ → ℝ :=
  Primitive.U w.xi w.eta row2Charges

theorem row2U_continuous (w : Values) (hw : AlgebraicN1 w) : Continuous (row2U w) := by
  unfold row2U Primitive.U
  apply continuous_const.add
  generalize row2Charges = charges
  induction charges with
  | nil => exact continuous_const
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    convert ((continuous_const.mul
      (Primitive.term_continuous w.xi w.eta c.1 hw.eta_pos)).add ih) using 1


/-- The junction primitive is now the actual explicit curve U. Only its
outward numerical signs remain inputs, uniformly over the algebraic box. -/
theorem row2_junction
    (hl : ∀ w, AlgebraicN1 w → Box w → row2U w jLo < 0)
    (hu : ∀ w, AlgebraicN1 w → Box w → 0 < row2U w jHi) :
    ∃ (w : Values) (j : ℝ), N1 w j ∧ Box w ∧ j ∈ Ioo (jLo : ℝ) jHi ∧
      row2U w j = 0 ∧ cubic w.s = 0 ∧
      n w.v w.s = -p w.s * Real.sqrt (q w.s) ∧ N2 w.v := by
  exact exists_numbers_of_primitive_signs row2U
    (fun w hw _ => (row2U_continuous w hw).continuousOn) hl hu

#print axioms row2_junction
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy

