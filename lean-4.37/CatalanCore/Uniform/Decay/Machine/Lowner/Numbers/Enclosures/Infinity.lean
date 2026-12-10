module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Finite
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
open MeasureTheory Set Complex Polynomial
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
open Integrals CoverAux Band

structure InfinityLayoutFits (d : Data) (B : Polynomial ℂ) (L : Coefficients.Layout) : Prop where
  radicand : ((InfinityFactors.fromData d).radicandPolynomial 2).natDegree<L.radCount
  numerator : B.natDegree<L.numCount
  denominator : ((InfinityFactors.fromData d).denominatorPolynomial 2).natDegree<L.denCount

noncomputable abbrev infinityParameters (d : Data) (B : Polynomial ℂ) (L : Coefficients.Layout) :=
  Coefficients.encode L ((InfinityFactors.fromData d).radicandPolynomial 2) B
    ((InfinityFactors.fromData d).denominatorPolynomial 2)

noncomputable abbrev infinityBranch (d : Data) (M : ℚ×ℚ) : ℝ → ℂ :=
  fun t => (InfinityFactors.fromData d).radical 2 t/Coefficients.normalizer M

 theorem infinity_scaled_value (d : Data) (B : Polynomial ℂ) (L : Coefficients.Layout)
    (M : ℚ×ℚ) (K : ℚ) (hf : InfinityLayoutFits d B L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0) :
    (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
      (infinityParameters d B L) (infinityBranch d M) t)=
      ∫ t in Ioo (0:ℝ) 1,B.eval (t:ℂ)/
        ((InfinityFactors.fromData d).denominator 2 t*(InfinityFactors.fromData d).radical 2 t) := by
  change (K:ℂ)*(∫ t in Ioo (0:ℝ) 1,(Coefficients.descriptor L M K).integrand
    (Coefficients.encode L ((InfinityFactors.fromData d).radicandPolynomial 2) B
      ((InfinityFactors.fromData d).denominatorPolynomial 2))
    (fun t => (InfinityFactors.fromData d).radical 2 t/Coefficients.normalizer M) t)= _
  rw [Coefficients.scaled_integral L M K _ _ _ hf.radicand hf.numerator hf.denominator _ hM hK]
  simp_rw [InfinityFactors.denominatorPolynomial_eval]

 theorem phaseInfinity_re_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : InfinityLayoutFits n.data (InfinityFactors.phasePolynomial n.data 2) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (Coefficients.descriptor L M K)
      (infinityParameters n.data (InfinityFactors.phasePolynomial n.data 2) L) (infinityBranch n.data M)) :
    (S.result.scale K).Contains n.phaseValue.re :=
  S.scaled_contains K (infinity_scaled_value n.data _ L M K hf hM hK)

 theorem phaseInfinity_im_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : InfinityLayoutFits n.data (InfinityFactors.phasePolynomial n.data 2) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (imagDescriptor (Coefficients.descriptor L M K))
      (infinityParameters n.data (InfinityFactors.phasePolynomial n.data 2) L) (infinityBranch n.data M)) :
    (S.result.scale K).Contains n.phaseValue.im :=
  S.scaled_imaginary_contains K (infinity_scaled_value n.data _ L M K hf hM hK)

 theorem levelValue_contains {D : ClassDRationalDesign} (n : NumbersAlgebra D)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : InfinityLayoutFits n.data (InfinityFactors.levelPolynomial n.data 2) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (Coefficients.descriptor L M K)
      (infinityParameters n.data (InfinityFactors.levelPolynomial n.data 2) L) (infinityBranch n.data M)) :
    ((S.result.scale K).scale (-1)).Contains n.levelValue := by
  have hh := S.scaled_contains K (infinity_scaled_value n.data _ L M K hf hM hK)
  have hn := RatInterval.contains_scale hh (-1)
  simpa only [NumbersAlgebra.levelValue,Rat.cast_neg,Rat.cast_one,neg_one_mul] using hn

 theorem L_contains {D : ClassDRationalDesign} (n : Numbers D)
    (L : Coefficients.Layout) (M : ℚ×ℚ) (K : ℚ)
    (hf : InfinityLayoutFits n.data (InfinityFactors.levelPolynomial n.data 2) L)
    (hM : Coefficients.normalizer M≠0) (hK : K≠0)
    (S : BoxEvaluation (Coefficients.descriptor L M K)
      (infinityParameters n.data (InfinityFactors.levelPolynomial n.data 2) L) (infinityBranch n.data M)) :
    ((S.result.scale K).scale (-1)).Contains n.L := by
  rw [n.level_eq]
  exact levelValue_contains n.toNumbersAlgebra L M K hf hM hK S

#print axioms infinity_scaled_value
#print axioms phaseInfinity_re_contains
#print axioms phaseInfinity_im_contains
#print axioms levelValue_contains
#print axioms L_contains
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures
