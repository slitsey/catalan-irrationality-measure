module

public import CatalanCore.Uniform.Root.G239.Curve.NodeBox
public import CatalanCore.Uniform.Root.G239.Curve.NodeRowCentre

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanCore.Uniform.Decay.CurveSign

theorem nodeWeight_succ (i : Fin 9) : nodeWeight i.succ=5 := by
  fin_cases i <;> rfl

theorem nodePacked_deviation (t : ℝ) (x : Fin 9 → ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ))
    (hx : x∈nodeIntegerCertificate.carrier) (i : Fin 10) :
    ‖(Fin.cons t x : Fin 10 → ℝ) i-nodeCentreCoordinate i‖ ≤
      (nodeWeight i : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hw : nodeWeight (0 : Fin 10)=1 := by rfl
    rw [hw,Nat.cast_one,one_mul,Fin.cons_zero,nodeCentreCoordinate,Real.norm_eq_abs]
    simp only [Fin.val_zero]
    have hlo := ht.1
    have hhi := ht.2
    simp only [nodeParameterLo,nodeParameterHi] at hlo hhi
    push_cast at hlo hhi
    rw [sub_div] at hlo
    rw [add_div] at hhi
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [nodeWeight_succ]
    have hh := hx j
    simpa only [KrawczykCert.realCentre,nodeIntegerCertificate,Fin.cons_succ,
      nodeCentreCoordinate,Fin.val_succ,Real.norm_eq_abs,Rat.cast_div,Rat.cast_mul,
      Rat.cast_ofNat,Rat.cast_intCast,Nat.cast_ofNat,mul_div_assoc] using hh

theorem nodeRow_wholeBox (t : ℝ) (x : Fin 9 → ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ))
    (hx : x∈nodeIntegerCertificate.carrier) (i : Fin 99) :
    (IntegerSystem.liftBounds
      ((nodeListBounds[i.val]!).1-nodeListDelta*nodeListMasses[i.val]!,
       (nodeListBounds[i.val]!).2+nodeListDelta*nodeListMasses[i.val]!) nodeListScale).Contains
      (ListPolynomial.value (ListPolynomial.densePolynomial nodeListRows[i.val]! nodeListBasis)
        (List.ofFn (Fin.cons t x : Fin 10 → ℝ))) := by
  let z : Fin 10 → ℝ := Fin.cons t x
  have hz := nodePacked_deviation t x ht hx
  have hvar := nodeDense_variation nodeListRows[i.val]! z (nodePoint_bound z hz)
    nodeCentre_bound hz
  rw [(nodeRow_spec i).2.2] at hvar
  have hcentre := nodeDenseCentre_bounds nodeListRows[i.val]!
  rw [(nodeRow_spec i).2.1] at hcentre
  have he := abs_le.mp hvar
  simp only [IntegerSystem.liftBounds,RatInterval.Contains]
  push_cast
  simp only [sub_div,add_div]
  dsimp only [z] at he
  have hmul : (nodeListMasses[i.val]! : ℝ)*((nodeListDelta : ℝ)/(nodeListScale : ℝ)) =
      (nodeListDelta : ℝ)*(nodeListMasses[i.val]! : ℝ)/(nodeListScale : ℝ) := by ring
  rw [hmul] at he
  constructor <;> linarith [hcentre.1,hcentre.2,he.1,he.2]

#print axioms nodePacked_deviation
#print axioms nodeRow_wholeBox

end CatalanCore.Uniform.Root.G239.Curve
