module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Sample
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Values
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FixedLayout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open MeasureTheory Set Complex Polynomial
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
open Integrals CoverAux Band

structure FiniteLayoutFits (g : FiniteFactors) (m : ℕ) (B : Polynomial ℂ) (L : Coefficients.Layout) : Prop where
  radicand : (g.radicandPolynomial m).natDegree<L.radCount
  numerator : B.natDegree<L.numCount
  denominator : (g.denominatorPolynomial m).natDegree<L.denCount

noncomputable abbrev momentParameters {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (q : ℝ) (j : ℕ) (c : ℂ) (L : Coefficients.Layout) :=
  (n.factors q).encoded 4 L (n.momentPolynomial q j c)

noncomputable abbrev momentBranch {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (q : ℝ) (M : ℚ×ℚ) : ℝ → ℂ := fun t => (n.factors q).radical 4 t/Coefficients.normalizer M

 theorem W_scaled_value {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 1 1) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
      (momentParameters n q 1 1 L) (momentBranch n q M) t)=rawPhase n.data n.potential q := by
  have hh := FiniteFactors.firstDescriptor_fixedLayout (n.factors_match q) (n.factors_valid q)
    n.admissible n.endpoints_uncharged n.phase_spec.1 n.phase_spec.2.2.1 n.phase_spec.2.1
    2 (by decide) L M K hf.radicand hf.numerator hf.denominator hM hK
  dsimp only at hh
  rw [n.factors_endpoint] at hh
  exact hh

 theorem V_scaled_value {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 2 (1/2)) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
      (momentParameters n q 2 (1/2) L) (momentBranch n q M) t)=
      boundaryTrace (coverSecond n.data n.phase) (rawLift n.data q) := by
  have hh := FiniteFactors.secondDescriptor_fixedLayout (n.factors_match q) (n.factors_valid q)
    n.admissible n.endpoints_uncharged n.phase_spec.1 n.phase_spec.2.2.1 n.phase_spec.2.1
    2 (by decide) L M K hf.radicand hf.numerator hf.denominator hM hK
  dsimp only at hh
  rw [n.factors_endpoint] at hh
  exact hh

 theorem W_re_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 1 1) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (Coefficients.descriptor L M K) (momentParameters n q 1 1 L) (momentBranch n q M)) :
    (S.result.scale K).Contains (n.U q) :=
  S.scaled_contains K (W_scaled_value n q L M K hf hM hK)

 theorem W_im_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 1 1) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (imagDescriptor (Coefficients.descriptor L M K))
      (momentParameters n q 1 1 L) (momentBranch n q M)) :
    (S.result.scale K).Contains (rawPhase n.data n.potential q).im :=
  S.scaled_imaginary_contains K (W_scaled_value n q L M K hf hM hK)

 theorem V_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D) (q : ℝ)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : FiniteLayoutFits (n.factors q) 4 (n.momentPolynomial q 2 (1/2)) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (Coefficients.descriptor L M K) (momentParameters n q 2 (1/2) L) (momentBranch n q M)) :
    (S.result.scale K).Contains (n.V q) :=
  S.scaled_contains K (V_scaled_value n q L M K hf hM hK)

#print axioms W_scaled_value
#print axioms V_scaled_value
#print axioms W_re_contains
#print axioms W_im_contains
#print axioms V_contains
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
