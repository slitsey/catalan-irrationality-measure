module

public import CatalanCore.Uniform.Root.G239.Curve.NodeInput
public import CatalanCore.Uniform.Root.G239.Curve.NodeControl
public import CatalanCore.Uniform.Root.G239.Curve.BasisTable

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

noncomputable def nodeCentreVector : List ℝ :=
  nodeListCentre.map (fun (c : ℤ) => (c : ℝ)/(nodeListScale : ℝ))

theorem nodeCentreBasis_bounds :
    List.Forall₂ (fun (b : ℤ) (x : ℝ) => (b : ℝ)≤x ∧ x≤(b : ℝ)+1)
      nodeListLower ((nodeListBasis.map (fun es => ListPolynomial.monomial es nodeCentreVector)).map
        (fun (x : ℝ) => (nodeListScale : ℝ)*x)) := by
  have h := of_decide_eq_true nodeListShared_checked
  obtain ⟨hC,hB,hL,hM,hRows,hBounds,hMass,hPowC,hPowR,hPowS,hAll,hAffine,hBox⟩ := h
  have hp : ((List.range 12).map (fun k => nodeListScale^k))=nodeListScalePowers := by
    change [((List.range 12).map (fun k => nodeListScale^k))]=[nodeListScalePowers] at hPowS
    exact List.cons.inj hPowS |>.1
  apply ListPolynomial.basisTable_centre nodeListBasis nodeListLower nodeListBasisMass
    10 11 8 nodeListCentre [4,4,2,2,1,3,1,1,1,1] [1,5,5,5,5,5,5,5,5,5]
    nodeListScale nodeScale_pos (by decide) hC rfl (hL.trans hM.symm)
  simpa only [hPowC,hPowR,hp] using nodeBasisPairs_checked

theorem nodeDenseCentre_bounds (a : List ℤ) :
    ((ListPolynomial.denseBounds a nodeListLower).1 : ℝ)/(nodeListScale : ℝ) ≤
      ListPolynomial.value (ListPolynomial.densePolynomial a nodeListBasis) nodeCentreVector ∧
    ListPolynomial.value (ListPolynomial.densePolynomial a nodeListBasis) nodeCentreVector ≤
      ((ListPolynomial.denseBounds a nodeListLower).2 : ℝ)/(nodeListScale : ℝ) := by
  rw [ListPolynomial.densePolynomial_value]
  exact ListPolynomial.denseBounds_scaled a nodeListLower _ (nodeListScale : ℝ)
    (by exact_mod_cast nodeScale_pos) nodeCentreBasis_bounds

#print axioms nodeCentreBasis_bounds
#print axioms nodeDenseCentre_bounds

end CatalanCore.Uniform.Root.G239.Curve
