module
public import CatalanCore.Uniform.Decay.Machine.Lowner.EP
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Helpers
open Lowner
open CatalanCore.Uniform.Decay.Class

theorem head_eq_of_rate (D : ClassDRationalDesign)
    (hexact : ∀ j,(D.pole j).headError=0) (j l : Fin D.poleCount)
    (hrate : (D.pole j).headRate=(D.pole l).headRate) : (D.pole j).head=(D.pole l).head := by
  funext r
  have hj : |((D.pole j).head r : ℝ)-((D.pole j).headRate : ℝ)*((D.stride*r : ℕ) : ℝ)| ≤ 0 := by
    simpa only [hexact j] using D.head_close r j
  have hl : |((D.pole l).head r : ℝ)-((D.pole l).headRate : ℝ)*((D.stride*r : ℕ) : ℝ)| ≤ 0 := by
    simpa only [hexact l] using D.head_close r l
  have hj0 := abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
  have hl0 := abs_eq_zero.mp (le_antisymm hl (abs_nonneg _))
  rw [hrate] at hj0
  have he : ((D.pole j).head r : ℝ)=((D.pole l).head r : ℝ) := by linarith
  exact_mod_cast he

/-- Kept-slot classification uses finite rational/natural metadata only. -/
def keptCheck (D : ClassDRationalDesign) (j : Fin D.poleCount) (s : ℕ) : Bool :=
  (List.finRange D.poleCount).all (fun l => decide (¬ (l<j ∧
    (D.pole l).offset=(D.pole j).offset ∧ (D.pole l).headRate=(D.pole j).headRate ∧ s<(D.pole l).order)))

theorem keptCheck_sound (D : ClassDRationalDesign) (j : Fin D.poleCount) (s : ℕ)
    (hc : keptCheck D j s=true) : SlotKept D j s := by
  intro l hlt hoff hrate _ hord
  have hs := of_decide_eq_true (List.all_eq_true.mp hc l (List.mem_finRange l))
  exact hs ⟨hlt,hoff,hrate,hord⟩

theorem keptCheck_complete (D : ClassDRationalDesign) (hexact : ∀ j,(D.pole j).headError=0)
    (j : Fin D.poleCount) (s : ℕ) (h : SlotKept D j s) : keptCheck D j s=true := by
  apply List.all_eq_true.mpr
  intro l _
  apply decide_eq_true
  rintro ⟨hlt,hoff,hrate,hord⟩
  exact h l hlt hoff hrate (head_eq_of_rate D hexact l j hrate) hord

noncomputable def key {D : ClassDRationalDesign} (h : Helper D) : ℕ×ℕ := (h.1.val,h.2.val.val)

theorem key_injective (D : ClassDRationalDesign) : Function.Injective (key (D:=D)) := by
  intro a b he
  have hj : a.1=b.1 := Fin.ext (congrArg Prod.fst he)
  apply keptHelper_unique D a b
  · exact congrArg (fun j => (D.pole j).offset) hj
  · exact congrArg (fun j => (D.pole j).headRate) hj
  · exact congrArg (fun j => (D.pole j).head) hj
  · exact congrArg Prod.snd he

#print axioms head_eq_of_rate
#print axioms keptCheck_sound
#print axioms keptCheck_complete
#print axioms key_injective
end CatalanCore.Uniform.Decay.Machine.Direct.Helpers
