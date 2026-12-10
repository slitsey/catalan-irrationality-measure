module

public import CatalanCore.Uniform.Root.G239.Curve.NodeCentre
public import CatalanCore.Uniform.Root.G239.Curve.KrawczykIntervals

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeRow_spec (i : Fin 99) :
    nodeListRows[i.val]!.length=704 ∧
    ListPolynomial.denseBounds nodeListRows[i.val]! nodeListLower=nodeListBounds[i.val]! ∧
    ListPolynomial.denseMass nodeListRows[i.val]! nodeListBasisMass=nodeListMasses[i.val]! := by
  have h := of_decide_eq_true nodeListShared_checked
  obtain ⟨hC,hB,hL,hM,hRows,hBounds,hMass,hRest⟩ := h
  have hr : i.val<nodeListRows.length := by omega
  have hb : i.val<nodeListBounds.length := by omega
  have hm : i.val<nodeListMasses.length := by omega
  have hz : i.val<(List.zip nodeListBounds nodeListMasses).length := by
    simp only [List.length_zip]
    omega
  have hh := IntegerSystem.forall2_getElemBang nodeListRows_checked i.val hr hz
  have he : (List.zip nodeListBounds nodeListMasses)[i.val]! =
      (nodeListBounds[i.val]!,nodeListMasses[i.val]!) := by
    rw [getElem!_pos (List.zip nodeListBounds nodeListMasses) i.val hz,
      getElem!_pos nodeListBounds i.val hb,getElem!_pos nodeListMasses i.val hm]
    simp only [List.getElem_zip]
  rw [he] at hh
  exact hh

theorem nodeRow_centre_contains (i : Fin 99) :
    (IntegerSystem.liftBounds nodeListBounds[i.val]! nodeListScale).Contains
      (ListPolynomial.value (ListPolynomial.densePolynomial nodeListRows[i.val]! nodeListBasis)
        nodeCentreVector) := by
  have h := nodeDenseCentre_bounds nodeListRows[i.val]!
  rw [(nodeRow_spec i).2.1] at h
  simpa only [IntegerSystem.liftBounds,
    CatalanCore.Uniform.Decay.CurveSign.RatInterval.Contains,Rat.cast_div,Rat.cast_intCast] using h

#print axioms nodeRow_spec
#print axioms nodeRow_centre_contains

end CatalanCore.Uniform.Root.G239.Curve
