module

public import CatalanCore.Uniform.Root.G239.Curve.NodeListChecks
public import CatalanCore.Uniform.Root.G239.Curve.NodePolynomialBindings
public import CatalanCore.Uniform.Root.G239.Curve.DensePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.FiniteList

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeBasisPairs_checked :
    List.Forall₂ (fun (es : List ℕ) (lm : ℤ × ℤ) =>
      ListPolynomial.basisCheck es lm.1 lm.2 10 11 8 nodeListCentrePowers
        nodeListBoundPowers nodeListScalePowers [1,5,5,5,5,5,5,5,5,5]=true)
      nodeListBasis (List.zip nodeListLower nodeListBasisMass) := by
  have h := of_decide_eq_true nodeListShared_checked
  obtain ⟨hC,hB,hL,hM,hRows,hBounds,hMass,hPowC,hPowR,hPowS,hAll,hAffine,hBox⟩ := h
  apply List.forall₂_iff_zip.mpr
  refine ⟨?_,?_⟩
  · rw [List.length_zip,hB,hL,hM,min_self]
  · intro es lm hm
    exact List.all_eq_true.mp hAll (es,lm) hm

theorem nodeBasis_lengths : ∀ es ∈ nodeListBasis, es.length=10 := by
  apply IntegerSystem.forall_left_of_forall2 nodeBasisPairs_checked (fun es => es.length=10)
  intro es lm h
  simp only [ListPolynomial.basisCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,and_assoc] at h
  exact h.1

theorem nodeBasis_parameter_affine : ∀ es ∈ nodeListBasis, es[0]!≤1 := by
  have h := of_decide_eq_true nodeListShared_checked
  obtain ⟨hC,hB,hL,hM,hRows,hBounds,hMass,hPowC,hPowR,hPowS,hAll,hAffine,hBox⟩ := h
  intro es hes
  exact of_decide_eq_true (List.all_eq_true.mp hAffine es hes)

theorem nodeRawEquation_all (i : Fin 9) (Q : List ℕ → Prop)
    (hQ : ∀ es ∈ nodeListBasis, Q es) : ∀ t ∈ nodeRawEquations[i.val]!, Q t.2 := by
  have hRaw : nodeRawEquations.length=9 := by rfl
  have hSource : (nodeListRows.take 9).length=9 := nodeSourceBindings_eq.length_eq.trans hRaw
  have heq := IntegerSystem.forall2_getElemBang nodeSourceBindings_eq i.val
    (by simpa [hSource] using i.isLt) (by simpa [hRaw] using i.isLt)
  have h := ListPolynomial.densePolynomial_all ((nodeListRows.take 9)[i.val]!)
    nodeListBasis Q hQ
  rw [heq] at h
  exact h

theorem nodeRawEquation_lengths (i : Fin 9) :
    ∀ t ∈ nodeRawEquations[i.val]!, t.2.length=10 :=
  nodeRawEquation_all i (fun es => es.length=10) nodeBasis_lengths

#print axioms nodeBasisPairs_checked
#print axioms nodeBasis_lengths
#print axioms nodeBasis_parameter_affine
#print axioms nodeRawEquation_all

end CatalanCore.Uniform.Root.G239.Curve
