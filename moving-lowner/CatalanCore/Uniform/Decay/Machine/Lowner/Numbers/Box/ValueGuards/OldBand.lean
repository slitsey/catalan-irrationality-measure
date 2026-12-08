module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Bank
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Finite
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode
open Set
open CatalanCore.Uniform.Decay.Class
 theorem old_V_constant {D : ClassDRationalDesign} (N : Numbers D) {a b : ℝ}
    (ha : a∈Icc N.old.1 N.old.2) (hb : b∈Icc N.old.1 N.old.2) :
    N.toNumbersAlgebra.V a=N.toNumbersAlgebra.V b := by
  have step {a b : ℝ} (ha : a∈Icc N.old.1 N.old.2) (hb : b∈Icc N.old.1 N.old.2) (hab : a<b) :
      N.toNumbersAlgebra.V a=N.toNumbersAlgebra.V b := by
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope N.toNumbersAlgebra.V N.toNumbersAlgebra.U hab
      N.toNumbersAlgebra.V_continuous.continuousOn (fun t _ => N.toNumbersAlgebra.V_derivative t)
    have hz := N.old_zero_interval c ⟨ha.1.trans hc.1.le,hc.2.le.trans hb.2⟩
    rw [hz] at he
    have hv := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt hab))
    exact (sub_eq_zero.mp hv).symm
  rcases lt_trichotomy a b with h|rfl|h
  · exact step ha hb h
  · rfl
  · exact (step hb ha h).symm
 theorem old_physicalV_constant {D : ClassDRationalDesign} (N : Numbers D) :
    N.physicalV N.old.2=N.physicalV N.old.1 := by
  have hJ : N.J∈Icc N.old.1 N.old.2 := by
    rcases N.toNumbersAlgebra.J_cases with h|h <;> rw [h]
    · exact left_mem_Icc.mpr N.old_order
    · exact right_mem_Icc.mpr N.old_order
  have hL := old_V_constant N (left_mem_Icc.mpr N.old_order) hJ
  have hR := old_V_constant N (right_mem_Icc.mpr N.old_order) hJ
  simp only [Numbers.physicalV,hL,hR]
  split_ifs <;> ring
 theorem old_physicalU_zero {D : ClassDRationalDesign} (N : Numbers D) : N.physicalU N.old.1=0 := by
  simp only [Numbers.physicalU,N.old_zero,neg_zero,ite_self]
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode.old_V_constant
