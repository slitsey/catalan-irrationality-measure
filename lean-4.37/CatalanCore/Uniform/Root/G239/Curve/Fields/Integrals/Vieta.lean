module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Distinct
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Integrals.Primitive
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem quartic_vieta_sum {p : ℂ[X]} (hd : p.natDegree=4) {r : Fin 4 → ℂ}
    (hinj : Function.Injective r) (hr : ∀ k, p.eval (r k)=0) :
    p.coeff 3 = -p.coeff 4*∑ k, r k := by
  classical
  have hp : p ≠ 0 := by intro he; simp [he] at hd
  let s : Multiset ℂ := (Finset.univ : Finset (Fin 4)).val.map r
  have hsn : s.Nodup := Multiset.Nodup.map hinj Finset.univ.nodup
  have hsl : s ≤ p.roots := (Multiset.le_iff_subset hsn).mpr (by
    intro a ha
    obtain ⟨k,hk,hka⟩ := Multiset.mem_map.mp ha
    rw [← hka,Polynomial.mem_roots hp]
    exact hr k)
  have hse : s=p.roots := Multiset.eq_of_le_of_card_le hsl (by simpa [s,hd] using p.card_roots')
  have hsum : p.roots.sum=∑ k, r k := by rw [← hse]; rfl
  have hv := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hsum] at hv
  simpa [Polynomial.nextCoeff,Polynomial.leadingCoeff,hd] using hv

 theorem SheetFields.sum_sheets_off_node {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {z : ℂ} (hz : 0 < z.im) (hzw : z ≠ d.w) :
    ∑ k, y k z = ((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)/(z-1)-
      ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)/z := by
  have hreal (r : ℝ) : z ≠ (r : ℂ) := by
    intro he; have hi := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hi
    linarith
  have hz0 : z ≠ 0 := by simpa using hreal 0
  have hz1 : z-1 ≠ 0 := sub_ne_zero.mpr (by simpa using hreal 1)
  have hzn1 : z+1 ≠ 0 := by
    intro he
    apply hreal (-1)
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using eq_neg_of_add_eq_zero_left he
  have hdeg := h.degree z hz0 (by simpa using hreal 1) (by simpa using hreal (-1))
  have hv := quartic_vieta_sum hdeg (hy.upper_injective h hz hzw) (fun k => hy.quartic k z hz)
  have hc3 : (d.GPolynomial z).coeff 3 = -
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*z^3*(z-1)^2*(z+1)-
       ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*z^2*(z-1)^3*(z+1)) := by
    simp only [AlgebraicData.GPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] <;> norm_num
  have hc4 : (d.GPolynomial z).coeff 4=z^3*(z-1)^3*(z+1) := by simp only [AlgebraicData.GPolynomial,Polynomial.coeff_add,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X,Polynomial.coeff_C] <;> norm_num
  rw [hc3,hc4] at hv
  have he : (z^3*(z-1)^3*(z+1))*
      (((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)/(z-1)-
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)/z)=
      ((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ) : ℂ)*z^3*(z-1)^2*(z+1)-
        ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ) : ℂ)*z^2*(z-1)^3*(z+1) := by
    field_simp [hz0,hz1]
    <;> ring
  apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hz0) (pow_ne_zero 3 hz1)) hzn1))
  rw [he]
  linear_combination hv

#print axioms SheetFields.sum_sheets_off_node
end CatalanCore.Uniform.Root.G239.Curve
