module

public import CatalanCore.Uniform.Root.G239.Curve.NodeCentre
public import CatalanCore.Uniform.Root.G239.Curve.BasisMass
public import CatalanCore.Uniform.Root.G239.Curve.BasisVariation

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

def nodeRadiusBound (i : Fin 10) : ℤ := ([4,4,2,2,1,3,1,1,1,1] : List ℤ)[i.val]!
def nodeWeight (i : Fin 10) : ℕ := ([1,5,5,5,5,5,5,5,5,5] : List ℕ)[i.val]!
noncomputable def nodeCentreCoordinate (i : Fin 10) : ℝ :=
  (nodeListCentre[i.val]! : ℝ)/(nodeListScale : ℝ)

theorem nodeRadiusBound_one (i : Fin 10) : 1≤nodeRadiusBound i := by
  fin_cases i <;> decide

theorem nodeCentreVector_eq_ofFn : nodeCentreVector=List.ofFn nodeCentreCoordinate := by
  have hC : nodeListCentre.length=10 := (of_decide_eq_true nodeListShared_checked).1
  calc
    nodeCentreVector = (List.ofFn (fun i : Fin 10 => nodeListCentre[i.val]!)).map
        (fun (c : ℤ) => (c : ℝ)/(nodeListScale : ℝ)) :=
      congrArg (List.map (fun (c : ℤ) => (c : ℝ)/(nodeListScale : ℝ)))
        (IntegerSystem.ofFn_getElemBang nodeListCentre hC).symm
    _=_ := by rw [List.map_ofFn]; rfl

theorem nodeBasisMass_formula :
    List.Forall₂ (fun es m => es.length=10 ∧
      m=(ListPolynomial.weightedDegree es (List.ofFn nodeWeight) : ℤ)*
        ListPolynomial.integerMonomial es (List.ofFn nodeRadiusBound))
      nodeListBasis nodeListBasisMass := by
  have h := of_decide_eq_true nodeListShared_checked
  obtain ⟨hC,hB,hL,hM,hRows,hBounds,hMass,hPowC,hPowR,hPowS,hAll,hAffine,hBox⟩ := h
  have hp : ((List.range 12).map (fun k => nodeListScale^k))=nodeListScalePowers := by
    change [((List.range 12).map (fun k => nodeListScale^k))]=[nodeListScalePowers] at hPowS
    exact List.cons.inj hPowS |>.1
  have hcheck := nodeBasisPairs_checked
  rw [← hPowC,← hPowR,← hp] at hcheck
  have hh := ListPolynomial.basisTable_mass nodeListBasis nodeListLower nodeListBasisMass
    10 11 8 nodeListCentre [4,4,2,2,1,3,1,1,1,1] [1,5,5,5,5,5,5,5,5,5]
    nodeListScale nodeScale_pos (by decide) hC rfl (hL.trans hM.symm) hcheck
  have hR : List.ofFn nodeRadiusBound=[4,4,2,2,1,3,1,1,1,1] := by rfl
  have hw : List.ofFn nodeWeight=[1,5,5,5,5,5,5,5,5,5] := by rfl
  simpa only [hR,hw] using hh

theorem nodeDense_variation (a : List ℤ) (x : Fin 10 → ℝ)
    (hx : ∀ i, ‖x i‖≤(nodeRadiusBound i : ℝ))
    (hc : ∀ i, ‖nodeCentreCoordinate i‖≤(nodeRadiusBound i : ℝ))
    (hxc : ∀ i, ‖x i-nodeCentreCoordinate i‖≤
      (nodeWeight i : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ))) :
    |ListPolynomial.value (ListPolynomial.densePolynomial a nodeListBasis) (List.ofFn x)-
      ListPolynomial.value (ListPolynomial.densePolynomial a nodeListBasis) nodeCentreVector| ≤
      (ListPolynomial.denseMass a nodeListBasisMass : ℝ)*
        ((nodeListDelta : ℝ)/(nodeListScale : ℝ)) := by
  rw [nodeCentreVector_eq_ofFn]
  exact ListPolynomial.densePolynomial_variation a nodeListBasis nodeListBasisMass x
    nodeCentreCoordinate nodeRadiusBound nodeWeight _ nodeRadiusBound_one
    (div_nonneg (by exact_mod_cast nodeDelta_pos.le) (by exact_mod_cast nodeScale_pos.le))
    hx hc hxc nodeBasisMass_formula

#print axioms nodeBasisMass_formula
#print axioms nodeDense_variation

end CatalanCore.Uniform.Root.G239.Curve
