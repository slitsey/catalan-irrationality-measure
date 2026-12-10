module

public import CatalanCore.Uniform.Root.G239.Curve.NodeCertificate
public import CatalanCore.Uniform.Root.G239.Curve.NodeControl
public import CatalanCore.Uniform.Root.G239.Curve.IntegerMatrix
public import CatalanCore.Uniform.Root.G239.Curve.KrawczykBridge

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open IntegerSystem

private theorem ofFn_index {α : Type*} [Inhabited α] {n : ℕ}
    (f : Fin n → α) (i : Fin n) : (List.ofFn f)[i.val]! = f i := by
  rw [getElem!_pos (List.ofFn f) i.val (by simpa using i.isLt)]
  rw [List.getElem_ofFn]

def nodeIntegerA (i j : Fin 9) : ℤ := (nodeListPreconditioner[i.val]!)[j.val]!
def nodeIntegerB (i j : Fin 9) : ℤ := (nodeListInverseNumerator[i.val]!)[j.val]!

theorem nodeInteger_inverse (i j : Fin 9) :
    (∑ k, nodeIntegerB i k*nodeIntegerA k j) =
      if i=j then nodeListInverseDenominator else 0 := by
  obtain ⟨hDenLen,hDenPos,hALen,hARows,hBLen,hBRows,hDen,hInv,hJac,hParam,hRows⟩ :=
    nodeListKrawczyk_checked
  have hA : nodeListPreconditioner=List.ofFn (fun i => List.ofFn (nodeIntegerA i)) := by
    apply matrixList_eq_ofFn _ hALen
    intro row hr
    exact beq_iff_eq.mp (List.all_eq_true.mp hARows row hr)
  have hB : nodeListInverseNumerator=List.ofFn (fun i => List.ofFn (nodeIntegerB i)) := by
    apply matrixList_eq_ofFn _ hBLen
    intro row hr
    exact beq_iff_eq.mp (List.all_eq_true.mp hBRows row hr)
  have hCol : columnsOf 9 nodeListPreconditioner=
      List.ofFn (fun j => List.ofFn (fun k => nodeIntegerA k j)) := by
    calc
      _=columnsOf 9 (List.ofFn (fun i => List.ofFn (nodeIntegerA i))) := congrArg (columnsOf 9) hA
      _=_ := columnsOf_ofFn nodeIntegerA
  have hProduct := congrArg₂ matrixProduct hB hCol
  have hId : (List.range 9).map (fun i => (List.range 9).map
      (fun j => if i=j then nodeListInverseDenominator else 0)) =
      List.ofFn (fun i : Fin 9 => List.ofFn (fun j : Fin 9 =>
        if i.val=j.val then nodeListInverseDenominator else 0)) := by
    simp only [range_eq_ofFn,List.map_ofFn,Function.comp_def]
  have he := hProduct.symm.trans (hInv.trans hId)
  rw [matrixProduct_ofFn] at he
  have hEntry := congrArg (fun rows : List (List ℤ) => (rows[i.val]!)[j.val]!) he
  simpa only [ofFn_index,← Fin.ext_iff] using hEntry

theorem nodeCertificate_inverse :
    nodeIntegerCertificate.leftInverse * nodeIntegerCertificate.preconditioner = 1 := by
  have hDen : nodeListInverseDenominator≠0 := ne_of_gt nodeListKrawczyk_checked.2.2.2.2.2.2.1
  exact inverse_of_integer_identity nodeIntegerA nodeIntegerB nodeListScale
    nodeListInverseDenominator (ne_of_gt nodeScale_pos) hDen nodeInteger_inverse

#print axioms nodeInteger_inverse
#print axioms nodeCertificate_inverse

end CatalanCore.Uniform.Root.G239.Curve
