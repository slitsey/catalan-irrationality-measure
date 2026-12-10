module

public import CatalanCore.Uniform.Root.G239.Curve.NodeCentreInputs
public import CatalanCore.Uniform.Root.G239.Curve.NodeContraction
public import CatalanCore.Uniform.Root.G239.Curve.PreconditionedBound
public import CatalanCore.Uniform.Root.G239.Curve.PrefixList

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open IntegerSystem CatalanCore.Uniform.Decay.CurveSign

theorem nodePreconditionedCentre_abs (i : Fin 9) :
    |∑ k, (nodeIntegerCertificate.preconditioner i k : ℝ)*
      nodeAlgebraicValue (nodeParameterMiddle : ℝ) nodeIntegerCertificate.realCentre k| ≤
      (magnitude (intervalDot nodeListPreconditioner[i.val]! (nodeListBounds.take 9)) : ℝ)/
        (nodeListScale : ℝ)^2 := by
  have hAlen : (nodeListPreconditioner[i.val]!).length=9 := by
    have ha := nodeListKrawczyk_checked.2.2.1
    apply beq_iff_eq.mp
    apply List.all_eq_true.mp nodeListKrawczyk_checked.2.2.2.1
    rw [getElem!_pos nodeListPreconditioner i.val (by omega)]
    exact List.getElem_mem _
  have hBlen : nodeListBounds.length=99 := (of_decide_eq_true nodeListShared_checked).2.2.2.2.2.1
  have h := preconditioned_abs (nodeIntegerA i) (fun k : Fin 9 => nodeListBounds[k.val]!)
    (fun k => nodeAlgebraicValue (nodeParameterMiddle : ℝ) nodeIntegerCertificate.realCentre k)
    nodeListScale nodeScale_pos nodeValue_centre_contains
  have hA : List.ofFn (nodeIntegerA i)=nodeListPreconditioner[i.val]! :=
    ofFn_getElemBang _ hAlen
  rw [hA,ofFn_prefix nodeListBounds (by omega : 9≤nodeListBounds.length)] at h
  simpa only [nodeIntegerCertificate,Matrix.of_apply,Rat.cast_div,Rat.cast_intCast,nodeIntegerA] using h

theorem nodePreconditionedParameter_abs (i : Fin 9) :
    |∑ k, (nodeIntegerCertificate.preconditioner i k : ℝ)*nodeParameterValue k| ≤
      (magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter) : ℝ)/
        (nodeListScale : ℝ)^2 := by
  have hAlen : (nodeListPreconditioner[i.val]!).length=9 := by
    have ha := nodeListKrawczyk_checked.2.2.1
    apply beq_iff_eq.mp
    apply List.all_eq_true.mp nodeListKrawczyk_checked.2.2.2.1
    rw [getElem!_pos nodeListPreconditioner i.val (by omega)]
    exact List.getElem_mem _
  have h := preconditioned_abs (nodeIntegerA i) (fun k : Fin 9 => nodeListParameter[k.val]!)
    nodeParameterValue nodeListScale nodeScale_pos nodeParameterValue_contains
  have hA : List.ofFn (nodeIntegerA i)=nodeListPreconditioner[i.val]! :=
    ofFn_getElemBang _ hAlen
  rw [hA,ofFn_getElemBang nodeListParameter (by rfl : nodeListParameter.length=9)] at h
  simpa only [nodeIntegerCertificate,Matrix.of_apply,Rat.cast_div,Rat.cast_intCast,nodeIntegerA] using h

theorem nodeParameter_deviation (t : ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ)) :
    |t-(nodeParameterMiddle : ℝ)|≤(nodeListDelta : ℝ)/(nodeListScale : ℝ) := by
  have hlo := ht.1
  have hhi := ht.2
  simp only [nodeParameterLo,nodeParameterHi] at hlo hhi
  push_cast at hlo hhi
  rw [sub_div] at hlo
  rw [add_div] at hhi
  simp only [nodeParameterMiddle,Rat.cast_div,Rat.cast_intCast]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem nodeResidual_contains (t : ℝ)
    (ht : t∈Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ)) (i : Fin 9) :
    (nodeIntegerDefect i).Contains (∑ k, (nodeIntegerCertificate.preconditioner i k : ℝ)*
      nodeAlgebraicValue t nodeIntegerCertificate.realCentre k) := by
  have he : (∑ k, (nodeIntegerCertificate.preconditioner i k : ℝ)*
      nodeAlgebraicValue t nodeIntegerCertificate.realCentre k) =
      (∑ k, (nodeIntegerCertificate.preconditioner i k : ℝ)*
        nodeAlgebraicValue (nodeParameterMiddle : ℝ) nodeIntegerCertificate.realCentre k)+
      (t-(nodeParameterMiddle : ℝ))*(∑ k,
        (nodeIntegerCertificate.preconditioner i k : ℝ)*nodeParameterValue k) := by
    simp_rw [nodeValue_centre_affine t]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hs : (0 : ℝ)<(nodeListScale : ℝ) := by exact_mod_cast nodeScale_pos
  have hp : (0 : ℝ)≤(magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter) : ℝ)/
      (nodeListScale : ℝ)^2 := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hb : |∑ k, (nodeIntegerCertificate.preconditioner i k : ℝ)*
      nodeAlgebraicValue t nodeIntegerCertificate.realCentre k| ≤
      (magnitude (intervalDot nodeListPreconditioner[i.val]! (nodeListBounds.take 9)) : ℝ)/
        (nodeListScale : ℝ)^2+
      ((nodeListDelta : ℝ)/(nodeListScale : ℝ))*
        ((magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter) : ℝ)/
          (nodeListScale : ℝ)^2) := by
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (nodePreconditionedCentre_abs i)
      (mul_le_mul (nodeParameter_deviation t ht) (nodePreconditionedParameter_abs i)
        (abs_nonneg _) (div_nonneg (by exact_mod_cast nodeDelta_pos.le) hs.le))
  have hFrac :
      (magnitude (intervalDot nodeListPreconditioner[i.val]! (nodeListBounds.take 9)) : ℝ)/
        (nodeListScale : ℝ)^2+
      ((nodeListDelta : ℝ)/(nodeListScale : ℝ))*
        ((magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter) : ℝ)/
          (nodeListScale : ℝ)^2) =
      ((magnitude (intervalDot nodeListPreconditioner[i.val]! (nodeListBounds.take 9)) : ℝ)*
          (nodeListScale : ℝ)+
        (magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter) : ℝ)*
          (nodeListDelta : ℝ))/(nodeListScale : ℝ)^3 := by
    field_simp
    <;> ring
  rw [hFrac] at hb
  have hh := abs_le.mp hb
  simp only [nodeIntegerDefect,RatInterval.Contains]
  push_cast
  exact hh

#print axioms nodePreconditionedCentre_abs
#print axioms nodePreconditionedParameter_abs
#print axioms nodeResidual_contains

end CatalanCore.Uniform.Root.G239.Curve
