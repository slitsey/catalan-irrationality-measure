module

public import CatalanCore.Uniform.Root.G239.Curve.NodeListChecks
public import CatalanCore.Uniform.Root.G239.Curve.FiniteList

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

def nodeControlColumns (i : ℕ) : List (ℤ × List IntegerSystem.Bounds) :=
  (List.zip (List.range 9) nodeListJacobianColumns).map
    (fun jc => (if i=jc.1 then nodeListScale*nodeListScale else 0,jc.2))

theorem nodeControlRow_checked (i : Fin 9) :
    IntegerSystem.rowCheck nodeListScale nodeListDelta 5 1 10
      nodeListPreconditioner[i.val]! (nodeControlColumns i.val)
      (nodeListBounds.take 9) nodeListParameter=true := by
  obtain ⟨hDenLen,hDenPos,hALen,hARows,hBLen,hBRows,hDen,hInv,hJac,hParam,hRows⟩ :=
    nodeListKrawczyk_checked
  let p : ℕ × List ℤ → Bool := fun ia =>
    IntegerSystem.rowCheck nodeListScale nodeListDelta 5 1 10 ia.2
      (nodeControlColumns ia.1) (nodeListBounds.take 9) nodeListParameter
  have hall : (List.zip (List.range 9) nodeListPreconditioner).all p=true := hRows
  have h := IntegerSystem.all_zip_getElemBang (List.range 9) nodeListPreconditioner
    p (by simp) hALen hall i
  have hi : (List.range 9)[i.val]! = i.val := by
    rw [getElem!_pos _ _ (by simpa using i.isLt)]
    exact List.getElem_range _
  simpa only [p,hi] using h

theorem nodeScale_pos : 0<nodeListScale := by
  have h := IntegerSystem.rowCheck_spec nodeListScale nodeListDelta 5 1 10
    nodeListPreconditioner[0]! (nodeControlColumns 0) (nodeListBounds.take 9)
    nodeListParameter (nodeControlRow_checked 0)
  exact h.1

theorem nodeDelta_pos : 0<nodeListDelta := by
  have h := IntegerSystem.rowCheck_spec nodeListScale nodeListDelta 5 1 10
    nodeListPreconditioner[0]! (nodeControlColumns 0) (nodeListBounds.take 9)
    nodeListParameter (nodeControlRow_checked 0)
  exact h.2.1

#print axioms nodeControlRow_checked
#print axioms nodeScale_pos
#print axioms nodeDelta_pos

end CatalanCore.Uniform.Root.G239.Curve
