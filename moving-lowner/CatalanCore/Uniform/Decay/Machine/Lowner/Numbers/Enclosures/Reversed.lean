module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Chosen
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open MeasureTheory Set Complex Polynomial
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
open Integrals CoverAux Band

noncomputable abbrev reversedMomentParameters {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (q : ℝ) (j : ℕ) (c : ℂ) (L : Coefficients.Layout) :=
  Coefficients.encode L (Coefficients.reversePolynomial ((n.factors q).radicandPolynomial 4))
    (Coefficients.reversePolynomial (n.momentPolynomial q j c))
    (Coefficients.reversePolynomial ((n.factors q).denominatorPolynomial 4))

noncomputable abbrev reversedMomentBranch {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (q : ℝ) (M : ℚ×ℚ) : ℝ → ℂ := fun t => (n.factors q).radical 4 (1-t)/Coefficients.normalizer M

 theorem moment_reverse_integral {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (j : ℕ) (c : ℂ) (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q j c) L) :
    (∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
      (reversedMomentParameters n q j c L) (reversedMomentBranch n q M) t)=
    ∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
      (momentParameters n q j c L) (momentBranch n q M) t :=
  Coefficients.encoded_time_reverse_value L M K _ _ _ hf.radicand hf.numerator hf.denominator (momentBranch n q M)

 theorem W_scaled_reversed_value {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 1 1) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
      (reversedMomentParameters n q 1 1 L) (reversedMomentBranch n q M) t)=rawPhase n.data n.potential q := by
  rw [moment_reverse_integral n q 1 1 L M K hf]
  exact W_scaled_value n q L M K hf hM hK

 theorem V_scaled_reversed_value {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 2 (1/2)) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
      (reversedMomentParameters n q 2 (1/2) L) (reversedMomentBranch n q M) t)=
      boundaryTrace (coverSecond n.data n.phase) (rawLift n.data q) := by
  rw [moment_reverse_integral n q 2 (1/2) L M K hf]
  exact V_scaled_value n q L M K hf hM hK

 theorem W_re_reversed_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 1 1) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (Coefficients.descriptor L M K)
      (reversedMomentParameters n q 1 1 L) (reversedMomentBranch n q M)) :
    (S.result.scale K).Contains (n.U q) :=
  S.scaled_contains K (W_scaled_reversed_value n q L M K hf hM hK)

 theorem W_im_reversed_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 1 1) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (imagDescriptor (Coefficients.descriptor L M K))
      (reversedMomentParameters n q 1 1 L) (reversedMomentBranch n q M)) :
    (S.result.scale K).Contains (rawPhase n.data n.potential q).im :=
  S.scaled_imaginary_contains K (W_scaled_reversed_value n q L M K hf hM hK)

 theorem V_reversed_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 2 (1/2)) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (Coefficients.descriptor L M K)
      (reversedMomentParameters n q 2 (1/2) L) (reversedMomentBranch n q M)) :
    (S.result.scale K).Contains (n.V q) :=
  S.scaled_contains K (V_scaled_reversed_value n q L M K hf hM hK)

#print axioms W_re_reversed_contains
#print axioms W_im_reversed_contains
#print axioms V_reversed_contains
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures

