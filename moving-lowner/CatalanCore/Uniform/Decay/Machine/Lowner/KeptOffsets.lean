module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperSlots
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class

noncomputable def keptOffset (D : ClassDRationalDesign) (h : KeptHelper D) : ℚ :=
  1/2+((Fintype.equivFin (KeptHelper D) h).val : ℚ)/(2*(Fintype.card (KeptHelper D)+1))

theorem keptOffset_range (D : ClassDRationalDesign) (h : KeptHelper D) :
    1/2≤keptOffset D h ∧ keptOffset D h<1 := by
  have hi : ((Fintype.equivFin (KeptHelper D) h).val : ℚ)<Fintype.card (KeptHelper D) := by
    exact_mod_cast (Fintype.equivFin (KeptHelper D) h).isLt
  have hz := Nat.cast_nonneg (α := ℚ) (Fintype.equivFin (KeptHelper D) h).val
  have hd : (0 : ℚ)<2*(Fintype.card (KeptHelper D)+1) := by positivity
  unfold keptOffset
  constructor
  · exact le_add_of_nonneg_right (div_nonneg hz hd.le)
  · have hh : ((Fintype.equivFin (KeptHelper D) h).val : ℚ)/(2*(Fintype.card (KeptHelper D)+1))<1/2 := by
      apply (div_lt_iff₀ hd).mpr
      linarith
    linarith

theorem keptOffset_injective (D : ClassDRationalDesign) : Function.Injective (keptOffset D) := by
  intro a b he
  have hd : (2 : ℚ)*(Fintype.card (KeptHelper D)+1)≠0 := by positivity
  have hi : ((Fintype.equivFin (KeptHelper D) a).val : ℚ)=
      ((Fintype.equivFin (KeptHelper D) b).val : ℚ) := by
    unfold keptOffset at he
    exact (div_left_inj' hd).mp (add_left_cancel he)
  apply (Fintype.equivFin (KeptHelper D)).injective
  apply Fin.ext
  exact_mod_cast hi

#print axioms keptOffset_injective
end CatalanCore.Uniform.Decay.Machine.Lowner
