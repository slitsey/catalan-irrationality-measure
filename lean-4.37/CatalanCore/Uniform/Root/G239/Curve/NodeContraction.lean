module

public import CatalanCore.Uniform.Root.G239.Curve.NodeRows

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open IntegerSystem CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine.SolveAux.Period

theorem nodeDefect_magnitude (i : Fin 9) :
    (nodeIntegerDefect i).magnitude =
      ((magnitude (intervalDot nodeListPreconditioner[i.val]! (nodeListBounds.take 9)) : ℚ)*
          (nodeListScale : ℚ)+
        (magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter) : ℚ)*
          (nodeListDelta : ℚ))/(nodeListScale : ℚ)^3 := by
  have hs : (0 : ℚ)<(nodeListScale : ℚ) := by exact_mod_cast nodeScale_pos
  have hd : (0 : ℚ)<(nodeListDelta : ℚ) := by exact_mod_cast nodeDelta_pos
  simp only [nodeIntegerDefect,RatInterval.magnitude,abs_neg,max_self,
    Int.cast_add,Int.cast_mul,Int.cast_natCast]
  apply abs_of_nonneg
  positivity

theorem nodeCertificate_rows (i : Fin 9) :
    0<nodeIntegerCertificate.radius i ∧
    nodeIntegerCertificate.rowBound i≤nodeIntegerCertificate.contraction ∧
    (nodeIntegerDefect i).magnitude/nodeIntegerCertificate.radius i+
      nodeIntegerCertificate.rowBound i<1 := by
  obtain ⟨hS,hd,hr,hq0,hq1,hrow,hstrict⟩ := rowCheck_spec nodeListScale nodeListDelta 5 1 10
    nodeListPreconditioner[i.val]! (nodeControlColumns i.val) (nodeListBounds.take 9)
    nodeListParameter (nodeControlRow_checked i)
  have hn := normalized_inequalities nodeListScale nodeListDelta 5 1 10
    (magnitude (intervalDot nodeListPreconditioner[i.val]! (nodeListBounds.take 9)))
    (magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter))
    (errorMass nodeListPreconditioner[i.val]! (nodeControlColumns i.val))
    hS hd hr hq0 hq1 hrow hstrict
  have hQ : (errorMass nodeListPreconditioner[i.val]! (nodeControlColumns i.val) : ℚ)/
      (nodeListScale : ℚ)^2≤(1 : ℚ)/10 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simpa only [Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using hn.2.2.1
  have hStrict :
      (((magnitude (intervalDot nodeListPreconditioner[i.val]! (nodeListBounds.take 9)) : ℚ)*
            (nodeListScale : ℚ)+
          (magnitude (intervalDot nodeListPreconditioner[i.val]! nodeListParameter) : ℚ)*
            (nodeListDelta : ℚ))/(nodeListScale : ℚ)^3)/
        (5*(nodeListDelta : ℚ)/(nodeListScale : ℚ))+
      (errorMass nodeListPreconditioner[i.val]! (nodeControlColumns i.val) : ℚ)/
        (nodeListScale : ℚ)^2<1 := by exact_mod_cast hn.2.2.2
  refine ⟨?_,?_,?_⟩
  · change 0<(5 : ℚ)*(nodeListDelta : ℚ)/(nodeListScale : ℚ)
    exact div_pos (mul_pos (by norm_num) (by exact_mod_cast hd)) (by exact_mod_cast hS)
  · rw [nodeCertificate_rowBound]
    exact (show _≤(1 : ℚ)/10 from by simpa only [pow_two] using hQ)
  · rw [nodeDefect_magnitude,nodeCertificate_rowBound]
    simpa only [nodeIntegerCertificate,pow_two] using hStrict

theorem nodeCertificate_checked : defectCheck nodeIntegerCertificate nodeIntegerDefect=true := by
  apply defectCheck_of_bounds
  · exact nodeCertificate_inverse
  · norm_num [nodeIntegerCertificate]
  · norm_num [nodeIntegerCertificate]
  · exact nodeCertificate_rows

#print axioms nodeDefect_magnitude
#print axioms nodeCertificate_rows
#print axioms nodeCertificate_checked

end CatalanCore.Uniform.Root.G239.Curve
