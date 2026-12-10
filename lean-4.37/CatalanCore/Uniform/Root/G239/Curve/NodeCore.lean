module

public import CatalanCore.Uniform.Root.G239.Curve.NodeCoreBinding
public import CatalanCore.Uniform.Root.G239.Curve.NodeDomain
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open ListPolynomial IntegerSystem

theorem nodeCore_negative (t : ℝ) (x : Fin 9 → ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ))
    (hx : x∈nodeIntegerCertificate.carrier) :
    (dataOfCoordinates (Fin.cons t x)).realNodeCore<0 := by
  obtain ⟨hlen,hbd,hmass,hsource,hneg,hden⟩ := of_decide_eq_true nodeCore_checked
  let z : Fin 10 → ℝ := Fin.cons t x
  have hz := nodePacked_deviation t x ht hx
  have hv := nodeDense_variation nodeCoreRow z (nodePoint_bound z hz) nodeCentre_bound hz
  rw [hsource,hmass] at hv
  have hc := nodeDenseCentre_bounds nodeCoreRow
  rw [hbd,hsource] at hc
  have he : (nodeCoreMass : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ))=
      (nodeListDelta : ℝ)*(nodeCoreMass : ℝ)/(nodeListScale : ℝ) := by ring
  rw [he] at hv
  have hs : (0 : ℝ)<(nodeListScale : ℝ) := by exact_mod_cast nodeScale_pos
  have hni : (nodeCoreBound.2 : ℝ)+(nodeListDelta : ℝ)*(nodeCoreMass : ℝ)<0 := by
    exact_mod_cast hneg
  have hu : value nodeCoreSource (List.ofFn z)≤
      ((nodeCoreBound.2 : ℝ)+(nodeListDelta : ℝ)*(nodeCoreMass : ℝ))/(nodeListScale : ℝ) := by
    rw [add_div]
    linarith [(abs_le.mp hv).2,hc.2]
  have hnraw := hu.trans_lt (div_neg_of_neg_of_pos hni hs)
  rw [nodeCore_physical] at hnraw
  have hd : (0 : ℝ)<(nodeCoreDenominator : ℝ) := by exact_mod_cast hden
  exact (mul_lt_mul_iff_left₀ hd).mp (by simpa [mul_comm,z] using hnraw)

theorem familyData_realNodeCore_negative (t : NodeParameter) : (familyData t).realNodeCore<0 := by
  have hx : nodeFamily t∈nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  exact nodeCore_negative t.val (nodeFamily t) t.property hx

theorem familyData_ca_bounds (t : NodeParameter) :
    (7/10 : ℝ)<(familyData t).ca ∧ (familyData t).ca<(4/5 : ℝ) := by
  have hx : nodeFamily t∈nodeIntegerCertificate.carrier :=
    (Classical.choose_spec exists_node_family).2 t |>.1
  have hh := nodePacked_deviation t.val (nodeFamily t) t.property hx (4 : Fin 10)
  change ‖(familyData t).ca-nodeCentreCoordinate 4‖≤
    (nodeWeight 4 : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ)) at hh
  rw [Real.norm_eq_abs] at hh
  have hlo : (7/10 : ℝ)<nodeCentreCoordinate 4-
      (nodeWeight 4 : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ)) := by
    norm_num [nodeCentreCoordinate,nodeWeight,nodeListCentre,nodeListDelta,nodeListScale]
  have hhi : nodeCentreCoordinate 4+
      (nodeWeight 4 : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ))<(4/5 : ℝ) := by
    norm_num [nodeCentreCoordinate,nodeWeight,nodeListCentre,nodeListDelta,nodeListScale]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

#print axioms familyData_realNodeCore_negative
#print axioms familyData_ca_bounds

end CatalanCore.Uniform.Root.G239.Curve
