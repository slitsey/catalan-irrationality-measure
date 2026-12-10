module

public import CatalanCore.Uniform.Root.G239.Curve.PhysicalBindings
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalReality
public import CatalanCore.Uniform.Root.G239.Curve.NodePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.NodeControl

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanMeasure.Parametric

noncomputable def physicalNodeValues {P : Parameters} (d : AlgebraicData P) : Fin 9 → ℝ :=
  ![(d.G d.ya d.ca).re,(d.Gy d.ya d.ca).re,(d.Gt d.ya d.ca).re,
    (d.G d.yw d.w).re,(d.G d.yw d.w).im,
    (d.Gy d.yw d.w).re,(d.Gy d.yw d.w).im,
    (d.Gt d.yw d.w).re,(d.Gt d.yw d.w).im]

theorem nodePhysical_component (z : Fin 10 → ℝ) (i : Fin 9) :
    ListPolynomial.value nodeRawEquations[i.val]! (List.ofFn z) =
      (nodeListDenominators[i.val]! : ℝ)*physicalNodeValues (dataOfCoordinates z) i := by
  fin_cases i
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical000 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical001 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical002 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical003 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical004 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical005 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical006 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical007 z
  · simpa [nodeRawEquations,nodeListDenominators,physicalNodeValues,dataOfCoordinates] using nodePhysical008 z

theorem physicalNodeValues_zero_nodes {P : Parameters} (d : AlgebraicData P)
    (h : physicalNodeValues d=0) : d.Nodes := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact Complex.ext (congrFun h 0) (AlgebraicData.G_real d d.ya d.ca)
  · exact Complex.ext (congrFun h 1) (AlgebraicData.Gy_real d d.ya d.ca)
  · exact Complex.ext (congrFun h 2) (AlgebraicData.Gt_real d d.ya d.ca)
  · exact Complex.ext (congrFun h 3) (congrFun h 4)
  · exact Complex.ext (congrFun h 5) (congrFun h 6)
  · exact Complex.ext (congrFun h 7) (congrFun h 8)

theorem nodeDenominator_ne_zero (i : Fin 9) : (nodeListDenominators[i.val]! : ℝ)≠0 := by
  have hlen := nodeListKrawczyk_checked.1
  have hpos := nodeListKrawczyk_checked.2.1
  have hm : nodeListDenominators[i.val]! ∈ nodeListDenominators := by
    rw [getElem!_pos nodeListDenominators i.val (by omega)]
    exact List.getElem_mem _
  have hh : (0 : ℤ)<nodeListDenominators[i.val]! :=
    of_decide_eq_true (List.all_eq_true.mp hpos _ hm)
  exact ne_of_gt (by exact_mod_cast hh)

theorem node_zero_nodes (t : ℝ) (x : Fin 9 → ℝ) (h : nodeAlgebraicValue t x=0) :
    (dataOfCoordinates (Fin.cons t x)).Nodes := by
  apply physicalNodeValues_zero_nodes
  funext i
  have hh := congrFun h i
  rw [nodeAlgebraicValue_raw,nodePhysical_component] at hh
  exact (mul_eq_zero.mp hh).resolve_left (nodeDenominator_ne_zero i)

#print axioms nodePhysical_component
#print axioms node_zero_nodes

end CatalanCore.Uniform.Root.G239.Curve
