module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.PoleTable
public import CatalanCore.Uniform.Content.Generic.UR.LownerHigherArmCarrierNV
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore.Uniform.Content.Shape
open scoped BigOperators Classical

noncomputable abbrev row18Design : ClassDRationalDesign :=
  armRationalCarrier (zeta3Pi2PlaneArm 1) (plane2Higher_covers 1) (plane2Higher_lattice 1)

noncomputable abbrev row19Design : ClassDRationalDesign :=
  armRationalCarrier (zeta3Pi4PlaneArm 1) (plane3Higher_covers 1) (plane3Higher_lattice 1)

theorem row18_shape :
    row18Design.blocks = altGeom (2*(247/3209)) (by norm_num) ∧
    row18Design.blocks.totalMass = 3456/3209 ∧
    poleTable row18Design = [(1/2,1,-1,0),(1,1,1,27200/407543),(1,2,-1,27200/407543)] ∧
    (∀ j, (row18Design.pole j).headError = 0) := by
  refine ⟨?_,?_,?_,fun j => rfl⟩
  · change altGeom _ _ = altGeom _ _
    congr 1
    decide +kernel +revert
  · rw [descriptor_mass]
    decide +kernel +revert
  · decide +kernel +revert

theorem row19_shape :
    row19Design.blocks = altGeom (13/100) (by norm_num) ∧
    row19Design.blocks.totalMass = 213/200 ∧
    poleTable row19Design = [(1,2,-1,8/167),(1,3,2,8/167)] ∧
    (∀ j, (row19Design.pole j).headError = 0) := by
  refine ⟨?_,?_,?_,fun j => rfl⟩
  · change altGeom _ _ = altGeom _ _
    congr 1
    decide +kernel +revert
  · rw [descriptor_mass]
    decide +kernel +revert
  · decide +kernel +revert

theorem row18_slotKept (j : Fin row18Design.poleCount) (s : ℕ) :
    SlotKept row18Design j s ↔ j.val ≠ 2 ∨ 1 ≤ s := by
  have ht : (zeta3Pi2PlaneArm 1).collectedTerms = [(1/2,1,-1),(1,1,1),(1,2,-1)] := by decide +kernel
  rcases j with ⟨j,hj⟩
  change j < (zeta3Pi2PlaneArm 1).collectedTerms.length at hj
  rw [ht] at hj
  norm_num only [List.length_cons, List.length_nil] at hj
  dsimp only [SlotKept, SlotKeptData, helperGeometryData, row18Design,
    armRationalCarrier, armCarrierPole, armCarrierTerm]
  simp only [Fin.forall_iff, ht, List.length_cons, List.length_nil, Fin.mk_lt_mk, Fin.val_mk]
  interval_cases j <;> simp only [Nat.forall_lt_succ_right'] <;> norm_num <;> omega

theorem row19_slotKept (j : Fin row19Design.poleCount) (s : ℕ) :
    SlotKept row19Design j s ↔ j.val = 0 ∨ 2 ≤ s := by
  have ht : (zeta3Pi4PlaneArm 1).collectedTerms = [(1,2,-1),(1,3,2)] := by decide +kernel
  rcases j with ⟨j,hj⟩
  change j < (zeta3Pi4PlaneArm 1).collectedTerms.length at hj
  rw [ht] at hj
  norm_num only [List.length_cons, List.length_nil] at hj
  dsimp only [SlotKept, SlotKeptData, helperGeometryData, row19Design,
    armRationalCarrier, armCarrierPole, armCarrierTerm]
  simp only [Fin.forall_iff, ht, List.length_cons, List.length_nil, Fin.mk_lt_mk, Fin.val_mk]
  interval_cases j <;> simp only [Nat.forall_lt_succ_right'] <;> norm_num <;> omega

private theorem kept_card_sum (D : ClassDRationalDesign) :
    Fintype.card (Helper D) = ∑ j : Fin D.poleCount,
      (Finset.univ.filter (fun s : Fin (D.pole j).order => SlotKept D j s.val)).card := by
  classical
  change Fintype.card (KeptHelper D) = _
  simp only [KeptHelper, KeptHelperData, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  exact Fintype.card_subtype _

theorem row18_helper_count : Fintype.card (Helper row18Design) = 3 := by
  classical
  rw [kept_card_sum]
  simp_rw [row18_slotKept]
  decide +kernel +revert

theorem row19_helper_count : Fintype.card (Helper row19Design) = 3 := by
  classical
  rw [kept_card_sum]
  simp_rw [row19_slotKept]
  decide +kernel +revert

#print axioms row18_shape
#print axioms row19_shape
#print axioms row18_helper_count
#print axioms row19_helper_count
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
