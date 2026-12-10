module

public import CatalanCore.Uniform.Root.G239.Curve.NodeMass
public import CatalanCore.Uniform.Root.G239.Curve.NodeCertificate

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

theorem nodeCentre_margin (i : Fin 10) :
    ‖nodeCentreCoordinate i‖ + (nodeWeight i : ℝ)*
      ((nodeListDelta : ℝ)/(nodeListScale : ℝ)) ≤ (nodeRadiusBound i : ℝ) := by
  have h := of_decide_eq_true nodeListShared_checked
  obtain ⟨hC,hB,hL,hM,hRows,hBounds,hMass,hPowC,hPowR,hPowS,hAll,hAffine,hBox⟩ := h
  have hh := IntegerSystem.all_zip_getElemBang nodeListCentre
    (List.zip ([4,4,2,2,1,3,1,1,1,1] : List ℤ) ([1,5,5,5,5,5,5,5,5,5] : List ℤ))
    (fun t => decide ((t.1.natAbs : ℤ)+t.2.2*nodeListDelta≤t.2.1*nodeListScale))
    hC rfl hBox i
  have hp : (List.zip ([4,4,2,2,1,3,1,1,1,1] : List ℤ)
      ([1,5,5,5,5,5,5,5,5,5] : List ℤ))[i.val]! =
      (nodeRadiusBound i,(nodeWeight i : ℤ)) := by fin_cases i <;> rfl
  rw [hp] at hh
  have hi := of_decide_eq_true hh
  change (nodeListCentre[i.val]!.natAbs : ℤ)+(nodeWeight i : ℤ)*nodeListDelta ≤
    nodeRadiusBound i*nodeListScale at hi
  have hb : |(nodeListCentre[i.val]! : ℝ)|+(nodeWeight i : ℝ)*(nodeListDelta : ℝ) ≤
      (nodeRadiusBound i : ℝ)*(nodeListScale : ℝ) := by exact_mod_cast hi
  have hs : (0 : ℝ)<(nodeListScale : ℝ) := by exact_mod_cast nodeScale_pos
  simp only [nodeCentreCoordinate,Real.norm_eq_abs,abs_div,abs_of_pos hs]
  rw [← mul_div_assoc,← add_div]
  exact (div_le_iff₀ hs).mpr hb

theorem nodeCentre_bound (i : Fin 10) : ‖nodeCentreCoordinate i‖≤(nodeRadiusBound i : ℝ) := by
  have h := nodeCentre_margin i
  have hd : (0 : ℝ)≤(nodeListDelta : ℝ)/(nodeListScale : ℝ) :=
    div_nonneg (by exact_mod_cast nodeDelta_pos.le) (by exact_mod_cast nodeScale_pos.le)
  linarith [mul_nonneg (Nat.cast_nonneg (nodeWeight i) : (0 : ℝ)≤_) hd]

theorem nodePoint_bound (x : Fin 10 → ℝ)
    (hxc : ∀ i, ‖x i-nodeCentreCoordinate i‖ ≤
      (nodeWeight i : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ))) (i : Fin 10) :
    ‖x i‖≤(nodeRadiusBound i : ℝ) := by
  have ht : ‖x i‖≤‖x i-nodeCentreCoordinate i‖+‖nodeCentreCoordinate i‖ := by
    simpa using norm_add_le (x i-nodeCentreCoordinate i) (nodeCentreCoordinate i)
  linarith [hxc i,nodeCentre_margin i]

#print axioms nodeCentre_margin
#print axioms nodePoint_bound

end CatalanCore.Uniform.Root.G239.Curve
