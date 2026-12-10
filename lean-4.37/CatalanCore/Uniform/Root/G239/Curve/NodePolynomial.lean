module

public import CatalanCore.Uniform.Root.G239.Curve.NodeCertificate
public import CatalanCore.Uniform.Root.G239.Curve.NodeInput

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeIntegerPolynomial_parameter_affine (i : Fin 9) :
    ∀ u ∈ nodeIntegerPolynomials i, u.powers 0≤1 := by
  intro u hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  change t.2[0]!≤1
  exact nodeRawEquation_all i (fun es => es[0]!≤1) nodeBasis_parameter_affine t ht

theorem nodeAlgebraic_parameter_affine (t c : ℝ) (x : Fin 9 → ℝ) (i : Fin 9) :
    nodeAlgebraicValue t x i = nodeAlgebraicValue c x i +
      (t-c)*IntegerPolynomial.value (IntegerPolynomial.derivative (nodeIntegerPolynomials i) 0)
        (Fin.cons c x) :=
  IntegerPolynomial.section_parameter_affine nodeIntegerPolynomials t c x i
    (nodeIntegerPolynomial_parameter_affine i)

theorem nodeAlgebraicValue_raw (t : ℝ) (x : Fin 9 → ℝ) (i : Fin 9) :
    nodeAlgebraicValue t x i = ListPolynomial.value nodeRawEquations[i.val]!
      (List.ofFn (Fin.cons t x : Fin 10 → ℝ)) := by
  change IntegerPolynomial.value (ListPolynomial.toPolynomial 10 nodeRawEquations[i.val]!)
    (Fin.cons t x) = _
  exact (ListPolynomial.value_toPolynomial nodeRawEquations[i.val]!
    (Fin.cons t x) (nodeRawEquation_lengths i)).symm

theorem nodeRawDerivative_eq (i : Fin 9) (j : Fin 10) :
    ListPolynomial.derivative nodeRawEquations[i.val]! j.val =
      ListPolynomial.densePolynomial ((nodeJacobianRows[i.val]!)[j.val]!) nodeListBasis := by
  have hRaw : nodeRawEquations.length=9 := by rfl
  have hJac : nodeJacobianRows.length=9 := nodeDerivativeBindings_eq.length_eq.symm.trans hRaw
  have hrow := IntegerSystem.forall2_getElemBang nodeDerivativeBindings_eq i.val
    (by simpa [hRaw] using i.isLt) (by simpa [hJac] using i.isLt)
  have hlen : (nodeJacobianRows[i.val]!).length=10 := by
    simpa only [List.length_range] using hrow.length_eq.symm
  have hentry := IntegerSystem.forall2_getElemBang hrow j.val
    (by simpa using j.isLt) (by rw [hlen]; exact j.isLt)
  have hj : (List.range 10)[j.val]! = j.val := by
    rw [getElem!_pos _ _ (by simpa using j.isLt)]
    exact List.getElem_range _
  simpa only [hj] using hentry

set_option maxRecDepth 4096 in
theorem nodeJacobianRow_index (i : Fin 9) (j : Fin 10) :
    (nodeJacobianRows[i.val]!)[j.val]! = nodeListRows[9+10*i.val+j.val]! := by
  fin_cases i <;> fin_cases j <;> rfl

theorem nodeAlgebraicDerivative_raw (t : ℝ) (x : Fin 9 → ℝ) (i j : Fin 9) :
    nodeAlgebraicDerivative t x (Pi.single j 1) i =
      ListPolynomial.value (ListPolynomial.densePolynomial
        nodeListRows[9+10*i.val+(j.val+1)]! nodeListBasis)
        (List.ofFn (Fin.cons t x : Fin 10 → ℝ)) := by
  change IntegerPolynomial.sectionDerivative nodeIntegerPolynomials t x (Pi.single j 1) i = _
  rw [IntegerPolynomial.sectionDerivative_column]
  change IntegerPolynomial.value (IntegerPolynomial.derivative
    (ListPolynomial.toPolynomial 10 nodeRawEquations[i.val]!) j.succ) (Fin.cons t x) = _
  rw [← ListPolynomial.toPolynomial_derivative nodeRawEquations[i.val]! j.succ
    (nodeRawEquation_lengths i)]
  rw [nodeRawDerivative_eq i j.succ,nodeJacobianRow_index i j.succ]
  exact (ListPolynomial.value_toPolynomial
    (ListPolynomial.densePolynomial nodeListRows[9+10*i.val+(j.val+1)]! nodeListBasis)
    (Fin.cons t x) (ListPolynomial.densePolynomial_lengths _ _ 10 nodeBasis_lengths)).symm

#print axioms nodeIntegerPolynomial_parameter_affine
#print axioms nodeAlgebraic_parameter_affine
#print axioms nodeRawDerivative_eq
#print axioms nodeAlgebraicDerivative_raw

end CatalanCore.Uniform.Root.G239.Curve
