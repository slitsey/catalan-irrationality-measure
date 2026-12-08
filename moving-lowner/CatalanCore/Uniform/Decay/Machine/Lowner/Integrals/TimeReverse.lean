module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientEncode
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBounded
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
open Polynomial MeasureTheory Set

noncomputable def reversePolynomial (p : Polynomial ℂ) : Polynomial ℂ := p.comp (1-X)

 theorem reversePolynomial_eval (p : Polynomial ℂ) (t : ℝ) :
    (reversePolynomial p).eval (t : ℂ)=p.eval ((1-t : ℝ) : ℂ) := by
  simp [reversePolynomial,Polynomial.eval_comp]

 theorem reversePolynomial_degree_le (p : Polynomial ℂ) : (reversePolynomial p).natDegree≤p.natDegree := by
  have hd : (1-X : Polynomial ℂ).natDegree≤1 := by
    exact (Polynomial.natDegree_sub_le 1 X).trans (by simp)
  calc
    _ ≤ p.natDegree*(1-X : Polynomial ℂ).natDegree := Polynomial.natDegree_comp_le
    _ ≤ p.natDegree*1 := Nat.mul_le_mul_left _ hd
    _ = _ := Nat.mul_one _

 theorem integral_time_reverse (F : ℝ→ℂ) :
    (∫t in Ioo (0 : ℝ) 1,F (1-t))=∫t in Ioo (0 : ℝ) 1,F t := by
  have hleft : (∫t in Ioo (0 : ℝ) 1,F (1-t))=∫t in (0 : ℝ)..1,F (1-t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  have hright : (∫t in Ioo (0 : ℝ) 1,F t)=∫t in (0 : ℝ)..1,F t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  rw [hleft,hright]
  simpa using intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) F 1

 theorem encoded_time_reverse_integrand (L : Layout) (M : ℚ×ℚ) (K : ℚ) (R B D : Polynomial ℂ)
    (hR : R.natDegree<L.radCount) (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount)
    (y : ℝ→ℂ) (t : ℝ) :
    (descriptor L M K).integrand (encode L (reversePolynomial R) (reversePolynomial B) (reversePolynomial D))
      (fun s=>y (1-s)) t = (descriptor L M K).integrand (encode L R B D) y (1-t) := by
  rw [encoded_integrand L M K (reversePolynomial R) (reversePolynomial B) (reversePolynomial D)
    ((reversePolynomial_degree_le R).trans_lt hR) ((reversePolynomial_degree_le B).trans_lt hB)
    ((reversePolynomial_degree_le D).trans_lt hD),encoded_integrand L M K R B D hR hB hD]
  rw [reversePolynomial_eval,reversePolynomial_eval]

/-- Reversal changes coefficient conditioning but preserves the exact complex integral. -/
theorem encoded_time_reverse_value (L : Layout) (M : ℚ×ℚ) (K : ℚ) (R B D : Polynomial ℂ)
    (hR : R.natDegree<L.radCount) (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount)
    (y : ℝ→ℂ) :
    (∫t in Ioo (0 : ℝ) 1,(descriptor L M K).integrand
      (encode L (reversePolynomial R) (reversePolynomial B) (reversePolynomial D)) (fun s=>y (1-s)) t)=
      ∫t in Ioo (0 : ℝ) 1,(descriptor L M K).integrand (encode L R B D) y t := by
  simp_rw [encoded_time_reverse_integrand L M K R B D hR hB hD]
  exact integral_time_reverse _

 theorem Regular.encoded_time_reverse {L : Layout} {M : ℚ×ℚ} {R B D : Polynomial ℂ} {y : ℝ→ℂ}
    (hR : R.natDegree<L.radCount) (hB : B.natDegree<L.numCount) (hD : D.natDegree<L.denCount)
    (h : Regular L M (encode L R B D) y) :
    Regular L M (encode L (reversePolynomial R) (reversePolynomial B) (reversePolynomial D)) (fun t=>y (1-t)) := by
  have hm : MapsTo (fun t : ℝ=>1-t) (Icc 0 1) (Icc 0 1) := by intro t ht; constructor <;> linarith [ht.1,ht.2]
  refine ⟨h.normalizer_ne,h.continuous.comp (continuous_const.sub continuous_id).continuousOn hm,?_,?_,?_,?_⟩
  · intro t ht
    rw [blockValue_encode L (reversePolynomial R) (reversePolynomial B) (reversePolynomial D) .radicand
      ((reversePolynomial_degree_le R).trans_lt hR)]
    simp only [polynomialBlock,reversePolynomial_eval]
    have hh := h.square (1-t) (hm ht)
    rw [blockValue_encode L R B D .radicand hR] at hh
    exact hh
  · intro t ht
    exact h.nonzero (1-t) (hm ht)
  · intro t ht
    rw [blockValue_encode L (reversePolynomial R) (reversePolynomial B) (reversePolynomial D) .denominator
      ((reversePolynomial_degree_le D).trans_lt hD)]
    simp only [polynomialBlock,reversePolynomial_eval]
    have hh := h.denominator_ne (1-t) (hm ht)
    rw [blockValue_encode L R B D .denominator hD] at hh
    exact hh
  · norm_num only [show (1 : ℝ)-1/2=1/2 by norm_num]
    exact h.sheet

#print axioms encoded_time_reverse_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.Coefficients
