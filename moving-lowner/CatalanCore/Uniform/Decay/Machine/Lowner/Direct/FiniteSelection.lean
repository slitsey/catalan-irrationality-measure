module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactory
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.FiniteFactory
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem nonzeroCheck_sound {n : ℕ} (e : Scalar n) (lo hi : Fin n → ℚ)
    {x : Fin n → ℝ} (hx : InBox lo hi x) (hc : nonzeroCheck e lo hi=true) : e.eval x≠0 := by
  have hh : Signs.scalarCheck .positive e lo hi=true ∨ Signs.scalarCheck .positive (.neg e) lo hi=true := by
    simpa only [nonzeroCheck,Bool.or_eq_true] using hc
  rcases hh with hh | hh
  · exact ne_of_gt (Signs.scalarCheck_sound .positive e lo hi hx hh)
  · have hn := Signs.scalarCheck_sound .positive (.neg e) lo hi hx hh
    change 0< -e.eval x at hn
    linarith

private theorem selected_remainder (xs ys : List ℝ) (q : ℝ) (b : Bool)
    (hp : xs.Perm (if b then q::ys else ys))
    (hn : b=false → q∉xs) : b=decide (q∈xs) ∧ (remainingFactors xs q b).Perm ys := by
  classical
  cases b
  · have hq := hn rfl
    exact ⟨by simp [hq],by simpa [remainingFactors] using hp⟩
  · have hq : q∈xs := hp.mem_iff.mpr (by simp)
    exact ⟨by simp [hq],by simpa [remainingFactors] using hp.erase q⟩

theorem roots_decomposition (g : GeometryFormat) (q : Scalar g.unknownCount) (x : Fin g.unknownCount → ℝ) :
    (g.branchIndices.map x).Perm (if atRoot g q then q.eval x::(roots g q).map x else (roots g q).map x) := by
  cases q with
  | param j =>
    by_cases hj : j∈g.branchIndices
    · simpa [atRoot,roots,hj,Scalar.eval,Expr.value] using (List.perm_cons_erase hj).map x
    · simp [atRoot,roots,hj,List.erase_of_not_mem hj]
  | const q => exact List.Perm.refl _
  | integral j => exact Fin.elim0 j
  | add p q => exact List.Perm.refl _
  | mul p q => exact List.Perm.refl _
  | neg q => exact List.Perm.refl _

theorem poles_decomposition (g : GeometryFormat) (q : Scalar g.unknownCount) (x : Fin g.unknownCount → ℝ) :
    ((g.simpleHeads++[1,g.e]).map (fun r : ℚ => (r : ℝ))).Perm
      (if atPole g q then q.eval x::(poles g q).map (fun r : ℚ => (r : ℝ)) else (poles g q).map (fun r : ℚ => (r : ℝ))) := by
  cases q with
  | const q =>
    by_cases hj : q∈g.simpleHeads++[1,g.e]
    · simpa [atPole,poles,hj,Scalar.eval,Expr.value] using (List.perm_cons_erase hj).map (fun r : ℚ => (r : ℝ))
    · simp [atPole,poles,hj,List.erase_of_not_mem hj]
  | param j => exact List.Perm.refl _
  | integral j => exact Fin.elim0 j
  | add p q => exact List.Perm.refl _
  | mul p q => exact List.Perm.refl _
  | neg q => exact List.Perm.refl _

theorem selection_absent (g : GeometryFormat) (q : Scalar g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) {x : Fin g.unknownCount → ℝ}
    (hx : InBox lo hi x) (hc : selectionCheck g q lo hi=true) :
    (atRoot g q=false → q.eval x∉g.branchIndices.map x) ∧
    (atPole g q=false → q.eval x∉(g.simpleHeads++[1,g.e]).map (fun r : ℚ => (r : ℝ))) := by
  have hh : (if atRoot g q then true else g.branchIndices.all (fun j =>
      nonzeroCheck (.add q (.neg (.param j))) lo hi))=true ∧
    (if atPole g q then true else (g.simpleHeads++[1,g.e]).all (fun r =>
      nonzeroCheck (.add q (.const (-r))) lo hi))=true := by
    simpa only [selectionCheck,Bool.and_eq_true] using hc
  constructor
  · intro hb hm
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
    have ht := hh.1
    rw [hb] at ht
    have hn := nonzeroCheck_sound _ lo hi hx (List.all_eq_true.mp ht j hj)
    change q.eval x+ -x j≠0 at hn
    apply hn
    linarith
  · intro hb hm
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
    have ht := hh.2
    rw [hb] at ht
    have hn := nonzeroCheck_sound _ lo hi hx (List.all_eq_true.mp ht r hr)
    change q.eval x+ ((-r : ℚ) : ℝ)≠0 at hn
    rw [Rat.cast_neg] at hn
    apply hn
    linarith

theorem model_selection {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : BoxFormat D) (q : Scalar B.dimension) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true)
    (hheads : ∀p∈B.geometry.heads,0<p.2) (hc : selectionCheck B.geometry q lo hi=true)
    (hpol : ((B.geometry.simpleHeads++[1,B.geometry.e]).map (fun r : ℚ => (r : ℝ))).Perm (allPoles (B.family.data x))) :
    let g := factors (B.family.data x) (q.eval x)
    atRoot B.geometry q=g.atRoot ∧ atPole B.geometry q=g.atPole ∧
    ((roots B.geometry q).map x).Perm g.roots ∧
    ((poles B.geometry q).map (fun r : ℚ => (r : ℝ))).Perm g.poles := by
  classical
  let d := B.family.data x
  have hr := B.agreement.roots_value x
  have hp := hpol
  have hab := selection_absent B.geometry q lo hi hx hc
  have hrd := roots_decomposition B.geometry q x
  have hpd := poles_decomposition B.geometry q x
  have hR := selected_remainder d.roots ((roots B.geometry q).map x) (q.eval x) (atRoot B.geometry q)
    (by simpa only [d,hr] using hrd) (by simpa only [d,hr] using hab.1)
  have hP := selected_remainder (allPoles d) ((poles B.geometry q).map (fun r : ℚ => (r : ℝ))) (q.eval x) (atPole B.geometry q)
    (hp.symm.trans hpd) (fun hb hm => hab.2 hb (hp.mem_iff.mpr hm))
  dsimp only
  change atRoot B.geometry q=decide (q.eval x∈d.roots) ∧
    atPole B.geometry q=decide (q.eval x∈allPoles d) ∧
    ((roots B.geometry q).map x).Perm (remainingFactors d.roots (q.eval x) (decide (q.eval x∈d.roots))) ∧
    ((poles B.geometry q).map (fun r : ℚ => (r : ℝ))).Perm (remainingFactors (allPoles d) (q.eval x) (decide (q.eval x∈allPoles d)))
  exact ⟨hR.1,hP.1,by rw [←hR.1]; exact hR.2.symm,by rw [←hP.1]; exact hP.2.symm⟩

#print axioms model_selection
end CatalanCore.Uniform.Decay.Machine.Direct.FiniteFactory
