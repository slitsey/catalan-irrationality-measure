module

public import CatalanCore.Uniform.Root.G239.Curve.NodeInverse
public import CatalanCore.Uniform.Root.G239.Curve.KrawczykRows
public import CatalanCore.Uniform.Root.G239.Curve.IndexedList

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open IntegerSystem

theorem nodeControlColumns_ofFn (i : Fin 9) :
    nodeControlColumns i.val=List.ofFn (fun j : Fin 9 =>
      (if i=j then nodeListScale*nodeListScale else 0,nodeListJacobianColumns[j.val]!)) := by
  have hlen : nodeListJacobianColumns.length=9 := by rfl
  have h := zip_range_map_eq_ofFn nodeListJacobianColumns hlen
    (fun j c => (if i.val=j then nodeListScale*nodeListScale else 0,c))
  simpa only [nodeControlColumns,← Fin.ext_iff] using h

theorem nodeCertificate_rowBound (i : Fin 9) :
    nodeIntegerCertificate.rowBound i =
      (errorMass nodeListPreconditioner[i.val]! (nodeControlColumns i.val) : ℚ)/
        ((nodeListScale : ℚ)*(nodeListScale : ℚ)) := by
  have hAlen : (nodeListPreconditioner[i.val]!).length=9 := by
    have hALen := nodeListKrawczyk_checked.2.2.1
    have hARows := nodeListKrawczyk_checked.2.2.2.1
    apply beq_iff_eq.mp
    apply List.all_eq_true.mp hARows
    rw [getElem!_pos nodeListPreconditioner i.val (by omega)]
    exact List.getElem_mem _
  have hJlen : ∀ j : Fin 9, (nodeListJacobianColumns[j.val]!).length=9 := by
    intro j
    fin_cases j <;> rfl
  have hJ : ∀ j : Fin 9, List.ofFn (fun k : Fin 9 =>
      (nodeListJacobianColumns[j.val]!)[k.val]!)=nodeListJacobianColumns[j.val]! := by
    intro j
    exact ofFn_getElemBang _ (hJlen j)
  have hr : (5 : ℚ)*(nodeListDelta : ℚ)/(nodeListScale : ℚ)≠0 := by
    exact div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast ne_of_gt nodeDelta_pos))
      (by exact_mod_cast ne_of_gt nodeScale_pos)
  have h := rowBound_eq_integer nodeIntegerCertificate nodeIntegerA
    (fun k j => (nodeListJacobianColumns[j.val]!)[k.val]!) nodeListScale nodeScale_pos
    (5*(nodeListDelta : ℚ)/(nodeListScale : ℚ)) hr (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) i
  simp_rw [hJ] at h
  have hAi : List.ofFn (nodeIntegerA i)=nodeListPreconditioner[i.val]! :=
    ofFn_getElemBang _ hAlen
  rw [hAi,← nodeControlColumns_ofFn i] at h
  exact h

#print axioms nodeControlColumns_ofFn
#print axioms nodeCertificate_rowBound

end CatalanCore.Uniform.Root.G239.Curve
