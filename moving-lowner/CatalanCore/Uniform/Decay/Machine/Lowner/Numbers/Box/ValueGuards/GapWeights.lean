module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Gaps
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PhaseChainSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode
open Set Band
open CatalanCore.Uniform.Decay.Class
open NumbersAlgebra.PhaseChain
 theorem gap_weight_of_claim {D : ClassDRationalDesign} (N : Numbers D) (iv : ℝ×ℝ)
    (p : Finset ℝ) (k : ℤ)
    (hq : (iv.1+iv.2)/2∈gapCell N.data N.toNumbersAlgebra.certificate N.J p)
    (hder : Derivation N.toNumbersAlgebra (.gap p k)) :
    N.gapWeight iv=1+2*nodeDensity N.data.e ((iv.1+iv.2)/2)+
      sideFactor N.J ((iv.1+iv.2)/2)*labelValue k := by
  have htheta : (rawPhase N.data N.toNumbersAlgebra.phase ((iv.1+iv.2)/2)).im=labelValue k :=
    (Derivation.sound N.toNumbersAlgebra N.phase_mark hder) _ hq
  rw [Numbers.gapWeight,prospectiveDensity_eq N.data N.toNumbersAlgebra.phase N.J hq.2.1]
  simp only [rawDensity,htheta]
  ring
 theorem gap_weight_at_sample {D : ClassDRationalDesign} (N : Numbers D) (iv : ℝ×ℝ)
    (p : Finset ℝ) (k : ℤ) (t : ℝ) (A : ℚ) (left : Bool)
    (hq : (iv.1+iv.2)/2∈gapCell N.data N.toNumbersAlgebra.certificate N.J p)
    (ht : t∈gapCell N.data N.toNumbersAlgebra.certificate N.J p)
    (hder : Derivation N.toNumbersAlgebra (.gap p k))
    (hA : (A:ℝ)=1+nodeDensity N.data.e t)
    (hside : (if left then (1:ℝ) else -1)=(if t<N.J then 1 else -1)) :
    N.gapWeight iv=((2*A-1+(if left then (1:ℚ) else -1)*(k:ℚ)/2:ℚ):ℝ) := by
  have hc := gapCell_coefficients N.data N.toNumbersAlgebra.certificate N.J hq ht
  rw [gap_weight_of_claim N iv p k hq hder,hc.1,hc.2]
  have hs : sideFactor N.J t=(if left then (1:ℝ) else -1)/Real.pi := by
    cases left <;> by_cases hh : t<N.J
    all_goals simp only [Bool.false_eq_true,ite_false,ite_true,hh] at hside ⊢
    all_goals norm_num at hside
    all_goals simp [sideFactor,hh,div_eq_mul_inv]
  rw [hs]
  push_cast
  rw [hA]
  unfold labelValue
  cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    field_simp [Real.pi_ne_zero] <;> ring
#print axioms gap_weight_of_claim
#print axioms gap_weight_at_sample
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode

