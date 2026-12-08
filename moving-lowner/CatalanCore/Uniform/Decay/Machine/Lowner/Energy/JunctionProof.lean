module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.JunctionBounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open Set
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Numbers

/-- The complete row2 algebraic data and a zero of the actual explicit
primitive, without numerical-sign or continuity hypotheses. -/
theorem exists_row2_numbers :
    ∃ (w : Values) (j : ℝ), N1 w j ∧ Box w ∧ j ∈ Ioo (-(27:ℝ)/100) (-(26:ℝ)/100) ∧
      row2U w j = 0 ∧ cubic w.s = 0 ∧
      n w.v w.s = -p w.s * Real.sqrt (q w.s) ∧ N2 w.v := by
  obtain ⟨w,hw,hb,hc,hbranch,hN2⟩ := exists_algebraicNumbers
  have hl := row2U_sign_4 w hb
  have hu := row2U_sign_5 w hb
  have he : -(13:ℝ)/50 = -(26:ℝ)/100 := by norm_num
  rw [he] at hu
  obtain ⟨j,hj,hz⟩ := intermediate_value_Icc (by norm_num : -(27:ℝ)/100 ≤ -(26:ℝ)/100)
    (row2U_continuous w hw).continuousOn ⟨hl.le,hu.le⟩
  have hjl : -(27:ℝ)/100 < j := by
    by_contra h
    have he : j = -(27:ℝ)/100 := le_antisymm (le_of_not_gt h) hj.1
    rw [he] at hz
    linarith
  have hjr : j < -(26:ℝ)/100 := by
    by_contra h
    have he : j = -(26:ℝ)/100 := le_antisymm hj.2 (le_of_not_gt h)
    rw [he] at hz
    linarith
  have hjg : j < -(g : ℝ) := hjr.trans (by norm_num [g])
  exact ⟨w,j,⟨hw,hjg,by norm_num [c],by norm_num [g]⟩,hb,⟨hjl,hjr⟩,hz,hc,hbranch,hN2⟩

#print axioms exists_row2_numbers
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
