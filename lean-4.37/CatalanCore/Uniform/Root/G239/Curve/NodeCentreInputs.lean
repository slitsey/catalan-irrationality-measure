module

public import CatalanCore.Uniform.Root.G239.Curve.NodePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.NodeDomain
public import CatalanCore.Uniform.Root.G239.Curve.IntegerColumns

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeSource_row (i : Fin 9) : nodeRawEquations[i.val]! =
    ListPolynomial.densePolynomial nodeListRows[i.val]! nodeListBasis := by
  have hRaw : nodeRawEquations.length=9 := by rfl
  have hTake : (nodeListRows.take 9).length=9 := nodeSourceBindings_eq.length_eq.trans hRaw
  have hRows : nodeListRows.length=99 := (of_decide_eq_true nodeListShared_checked).2.2.2.2.1
  have hi : i.val<(nodeListRows.take 9).length := by omega
  have h := IntegerSystem.forall2_getElemBang nodeSourceBindings_eq i.val hi (by omega)
  have he : (nodeListRows.take 9)[i.val]! = nodeListRows[i.val]! := by
    rw [getElem!_pos (nodeListRows.take 9) i.val hi,List.getElem_take]
    exact (getElem!_pos nodeListRows i.val (by omega)).symm
  rw [he] at h
  exact h.symm

theorem nodeCentre_pack :
    (Fin.cons (nodeParameterMiddle : ℝ) nodeIntegerCertificate.realCentre : Fin 10 → ℝ)=
      nodeCentreCoordinate := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero,nodeParameterMiddle,nodeCentreCoordinate,Fin.val_zero,
      Rat.cast_div,Rat.cast_intCast]
  · simp only [Fin.cons_succ,CatalanCore.Uniform.Decay.CurveSign.KrawczykCert.realCentre,
      nodeIntegerCertificate,nodeCentreCoordinate,Fin.val_succ,Rat.cast_div,Rat.cast_intCast]

theorem nodeValue_centre_contains (i : Fin 9) :
    (IntegerSystem.liftBounds nodeListBounds[i.val]! nodeListScale).Contains
      (nodeAlgebraicValue (nodeParameterMiddle : ℝ) nodeIntegerCertificate.realCentre i) := by
  rw [nodeAlgebraicValue_raw,nodeSource_row,nodeCentre_pack,← nodeCentreVector_eq_ofFn]
  exact nodeRow_centre_contains ⟨i.val,by omega⟩

noncomputable def nodeParameterValue (i : Fin 9) : ℝ :=
  IntegerPolynomial.value (IntegerPolynomial.derivative (nodeIntegerPolynomials i) 0)
    nodeCentreCoordinate

theorem nodeParameterValue_contains (i : Fin 9) :
    (IntegerSystem.liftBounds nodeListParameter[i.val]! nodeListScale).Contains
      (nodeParameterValue i) := by
  change (IntegerSystem.liftBounds nodeListParameter[i.val]! nodeListScale).Contains
    (IntegerPolynomial.value (IntegerPolynomial.derivative
    (ListPolynomial.toPolynomial 10 nodeRawEquations[i.val]!) 0) nodeCentreCoordinate)
  rw [← ListPolynomial.toPolynomial_derivative nodeRawEquations[i.val]! (0 : Fin 10)
    (nodeRawEquation_lengths i)]
  rw [nodeRawDerivative_eq i 0,nodeJacobianRow_index i 0]
  rw [← ListPolynomial.value_toPolynomial _ nodeCentreCoordinate
    (ListPolynomial.densePolynomial_lengths _ _ 10 nodeBasis_lengths)]
  rw [← nodeCentreVector_eq_ofFn]
  have hp := nodeListKrawczyk_checked.2.2.2.2.2.2.2.2.2.1
  rw [← hp,IntegerSystem.parameterColumn_entry]
  simpa only [Fin.val_zero,Nat.add_zero] using
    nodeRow_centre_contains ⟨9+10*i.val,by omega⟩

theorem nodeValue_centre_affine (t : ℝ) (i : Fin 9) :
    nodeAlgebraicValue t nodeIntegerCertificate.realCentre i =
      nodeAlgebraicValue (nodeParameterMiddle : ℝ) nodeIntegerCertificate.realCentre i+
        (t-(nodeParameterMiddle : ℝ))*nodeParameterValue i := by
  rw [nodeAlgebraic_parameter_affine t (nodeParameterMiddle : ℝ)]
  rw [nodeCentre_pack]
  rfl

#print axioms nodeValue_centre_contains
#print axioms nodeParameterValue_contains
#print axioms nodeValue_centre_affine

end CatalanCore.Uniform.Root.G239.Curve
