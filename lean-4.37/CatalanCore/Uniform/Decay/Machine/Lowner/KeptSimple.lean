module
public import CatalanCore.Uniform.Decay.Machine.Lowner.HelperSlots
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

theorem slots_kept_of_head_injective (D : ClassDRationalDesign)
    (hh : Function.Injective (fun j : Fin D.poleCount => (D.pole j).headRate))
    (j : Fin D.poleCount) (s : ℕ) : SlotKept D j s := by
  intro l hlt _ hrate _ _
  exact (ne_of_lt hlt) (hh hrate)

noncomputable def keptRawEquiv (D : ClassDRationalDesign)
    (hh : Function.Injective (fun j : Fin D.poleCount => (D.pole j).headRate)) :
    KeptHelper D ≃ RawHelper D where
  toFun h := ⟨h.1,h.2.val⟩
  invFun h := ⟨h.1,⟨h.2,slots_kept_of_head_injective D hh h.1 h.2.val⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem keptRawEquiv_fst (D : ClassDRationalDesign)
    (hh : Function.Injective (fun j : Fin D.poleCount => (D.pole j).headRate)) (h : KeptHelper D) :
    (keptRawEquiv D hh h).1=h.1 := rfl

theorem sum_keptHelpers_order_one (D : ClassDRationalDesign) (ho : ∀ j,(D.pole j).order=1)
    (hh : Function.Injective (fun j : Fin D.poleCount => (D.pole j).headRate))
    {A : Type*} [AddCommMonoid A] (f : Fin D.poleCount → A) :
    (∑ h : KeptHelper D,f h.1)=∑ j,f j := by
  classical
  calc
    _ = ∑ h : RawHelper D,f h.1 := by
      simpa only [keptRawEquiv_fst] using (keptRawEquiv D hh).sum_comp (fun h : RawHelper D => f h.1)
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      change (∑ _ : Fin (D.pole j).order,f j)=f j
      rw [ho j,Fin.sum_univ_one]

theorem two_head_injective {n : ℕ} (hn : n=2) (g : ℚ) (hg : g≠0)
    (f : Fin n → ℚ) (hf : ∀ j,f j=if j.val=0 then 0 else g) : Function.Injective f := by
  intro i j he
  have hi : i.val<2 := by simpa only [hn] using i.isLt
  have hj : j.val<2 := by simpa only [hn] using j.isLt
  rw [hf i,hf j] at he
  apply Fin.ext
  by_cases hi0 : i.val=0 <;> by_cases hj0 : j.val=0
  · omega
  · simp only [hi0,hj0,if_true,if_false] at he
    exact False.elim (hg he.symm)
  · simp only [hi0,hj0,if_true,if_false] at he
    exact False.elim (hg he)
  · omega

#print axioms sum_keptHelpers_order_one
end CatalanCore.Uniform.Decay.Machine.Lowner
