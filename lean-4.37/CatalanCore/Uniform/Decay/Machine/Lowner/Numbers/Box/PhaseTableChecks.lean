module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTable

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open SolveAux
open CatalanCore.Uniform.Decay.CurveSign

structure Table.Receipts {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (lo hi : Fin v→ℚ) : Prop where
  coordinates : f.coordinates.check lo hi=true
  endpoint : 1≤ f.endpoint
  manifest : manifestCheck f (T.ranges f)=true
  order : T.orderCheck f lo hi=true
  blocks : ∀ b∈T.blocks,b.check f lo hi=true
  samples : ∀ i,(T.samples i).check f lo hi=true
  old_band : f.coordinates.oldBand=true → ∃ b∈T.blocks,b.hasBand true=true
  probe_band : f.coordinates.openedProbe=true → ∃ b∈T.blocks,b.hasBand false=true
  plan : (T.plan f lo hi).check=true

theorem Table.receipts {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (lo hi : Fin v→ℚ)
    (hc : T.check f lo hi=true) : T.Receipts f lo hi := by
  simp only [Table.check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hC,hE⟩,hM⟩,hO⟩,hB⟩,hS⟩,hOld⟩,hP⟩,hQ⟩ := hc
  refine ⟨hC,of_decide_eq_true hE,hM,hO,List.all_eq_true.mp hB,?_,?_,?_,hQ⟩
  · intro i
    exact List.all_eq_true.mp hS i (List.mem_finRange i)
  · intro hb
    rw [if_pos hb] at hOld
    exact List.any_eq_true.mp hOld
  · intro hb
    rw [if_pos hb] at hP
    exact List.any_eq_true.mp hP

theorem Table.order_sound {v : ℕ} (T : Table v) (f : AlgebraicFamily v) (lo hi : Fin v→ℚ)
    {x : Fin v→ℝ} (hx : InBox lo hi x) (hc : T.orderCheck f lo hi=true) :
    (∀ i j : Fin T.blocks.length,i< j → ((T.blocks.get i).range f).2.eval x<((T.blocks.get j).range f).1.eval x) ∧
      (∀ (i : Fin (T.blocks.length+1)) (j : Fin T.blocks.length),
        if j.val< i.val then ((T.blocks.get j).range f).2.eval x<(T.samples i).point
          else (T.samples i).point<((T.blocks.get j).range f).1.eval x) := by
  have hh : (List.finRange T.blocks.length).all (fun i =>
      (List.finRange T.blocks.length).all (fun j => if i< j then Signs.scalarCheck .positive
        (.add ((T.blocks.get j).range f).1 (.neg ((T.blocks.get i).range f).2)) lo hi else true))=true ∧
      (List.finRange (T.blocks.length+1)).all (fun i =>
        (List.finRange T.blocks.length).all (fun j => Signs.scalarCheck .positive
          (if j.val< i.val then .add (.const (T.samples i).point) (.neg ((T.blocks.get j).range f).2)
            else .add ((T.blocks.get j).range f).1 (.const (-(T.samples i).point))) lo hi))=true := by
    simpa only [Table.orderCheck,Bool.and_eq_true] using hc
  constructor
  · intro i j hij
    have hrow := List.all_eq_true.mp hh.1 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hrow j (List.mem_finRange j)
    rw [if_pos hij] at hj
    have hv := Signs.scalarCheck_sound .positive _ lo hi hx hj
    change 0<((T.blocks.get j).range f).1.eval x+ -((T.blocks.get i).range f).2.eval x at hv
    linarith
  · intro i j
    have hrow := List.all_eq_true.mp hh.2 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hrow j (List.mem_finRange j)
    by_cases hji : j.val< i.val
    · rw [if_pos hji] at hj ⊢
      have hv := Signs.scalarCheck_sound .positive _ lo hi hx hj
      change 0<(T.samples i).point+ -((T.blocks.get j).range f).2.eval x at hv
      linarith
    · rw [if_neg hji] at hj ⊢
      have hv := Signs.scalarCheck_sound .positive _ lo hi hx hj
      have hv' : 0<((T.blocks.get j).range f).1.eval x+ -(T.samples i).point := by simpa [Relation.Holds,Scalar.eval,Expr.value] using hv
      linarith

#print axioms Table.receipts
#print axioms Table.order_sound

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase




