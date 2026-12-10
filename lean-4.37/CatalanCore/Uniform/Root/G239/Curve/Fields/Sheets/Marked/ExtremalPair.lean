module
public import Mathlib
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Finset

theorem minimum_double_fiber (v : Fin 4 → ℝ) (hm : Monotone v) (y : ℝ)
    (hy : ∀ i, y ≤ v i) (hc : (Finset.univ.filter (fun i => v i=y)).card = 2) :
    ∀ i, v i=y ↔ i=0 ∨ i=1 := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter (fun i => v i=y)
  have hS : S.card = 2 := hc
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by rw [hS]; norm_num : 0 < S.card)
  have hiy : v i=y := (Finset.mem_filter.mp hi).2
  have h0 : v 0=y := le_antisymm ((hm (show (0 : Fin 4) ≤ i by omega)).trans_eq hiy) (hy 0)
  have h0S : (0 : Fin 4) ∈ S := by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,h0]
  have hE : (S.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0S,hS]
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by rw [hE]; norm_num : 0 < (S.erase 0).card)
  have hj0 := (Finset.mem_erase.mp hj).1
  have hjy : v j=y := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
  have h1 : v 1=y := le_antisymm ((hm (show (1 : Fin 4) ≤ j by omega)).trans_eq hjy) (hy 1)
  have hsub : ({0,1} : Finset (Fin 4)) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,h0,h1]
  have he : ({0,1} : Finset (Fin 4)) = S := Finset.eq_of_subset_of_card_le hsub (by rw [hS]; norm_num)
  intro i
  have hh := congrArg (fun T : Finset (Fin 4) => i ∈ T) he.symm
  simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using Iff.of_eq hh
theorem antitone_minimum_double_fiber (v : Fin 4 → ℝ) (hm : Antitone v) (y : ℝ)
    (hy : ∀ i, y ≤ v i) (hc : (Finset.univ.filter (fun i => v i=y)).card=2) :
    ∀ i, v i=y ↔ i=2 ∨ i=3 := by
  classical
  have he : (Finset.univ.filter (fun i : Fin 4 => v i.rev=y)).card=
      (Finset.univ.filter (fun i : Fin 4 => v i=y)).card :=
    Finset.card_equiv Fin.revPerm (fun i => by simp)
  have hr : Monotone (fun i : Fin 4 => v i.rev) := fun i j hij => hm (Fin.rev_le_rev.mpr hij)
  intro i
  have hh := minimum_double_fiber (fun i : Fin 4 => v i.rev) hr y (fun i => hy i.rev) (he.trans hc) i.rev
  simpa only [Fin.rev_rev,Fin.rev_eq_iff,show (0 : Fin 4).rev=3 from rfl,
    show (1 : Fin 4).rev=2 from rfl,or_comm] using hh

#print axioms antitone_minimum_double_fiber
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
