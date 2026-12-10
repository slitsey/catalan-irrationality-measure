module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.PhysicalNode

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem discriminant_derivative_at_zero_double (a b c d e : ℂ[X]) (z : ℂ)
    (h0 : e.eval z=0) (h1 : d.eval z=0) :
    (quarticDiscriminant a b c d e).derivative.eval z =
      4*(c.eval z)^3*(4*a.eval z*c.eval z-(b.eval z)^2)*e.derivative.eval z := by
  unfold quarticDiscriminant
  simp only [Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_pow,Polynomial.derivative_ofNat,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_C,Polynomial.eval_zero]
  rw [h0,h1]
  norm_num <;> ring

theorem other_roots_simple_of_discriminant_first (c : Fin 5 → ℂ[X]) (z y : ℂ)
    (h0 : (quarticFamily c z).eval y=0) (hy : (quarticFamily c z).derivative.eval y=0)
    (hD : (familyDiscriminant c).derivative.eval z ≠ 0) :
    ∀ v : ℂ, v ≠ y → (quarticFamily c z).eval v=0 → (quarticFamily c z).derivative.eval v ≠ 0 := by
  let q := translatedCoefficients c y
  have hq0 : (q 0).eval z=0 := by
    change (familySlice c y).eval z=0
    rw [familySlice_eval]; exact h0
  have hq1 : (q 1).eval z=0 := by
    change (4*c 4*C (y^3)+3*c 3*C (y^2)+2*c 2*C y+c 1).eval z=0
    simpa [quarticFamily_derivative,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow] using hy
  have hDq : (familyDiscriminant q).derivative.eval z ≠ 0 := by
    simpa only [q,translated_discriminant] using hD
  apply other_roots_simple_of_residual_discriminant c z y h0 hy
  intro he
  have he' : 4*(q 4).eval z*(q 2).eval z-((q 3).eval z)^2=0 := by linear_combination -he
  have hf := discriminant_derivative_at_zero_double (q 4) (q 3) (q 2) (q 1) (q 0) z hq0 hq1
  rw [he',mul_zero,zero_mul] at hf
  exact hDq hf

theorem derivative_nonzero_of_multiplicity_one (p : ℂ[X]) (z : ℂ)
    (hp : p ≠ 0) (hm : p.rootMultiplicity z=1) : p.derivative.eval z ≠ 0 := by
  have h0 : p.eval z=0 := (rootMultiplicity_pos hp).mp (by omega)
  intro h1
  have htwo := (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨h0,h1⟩
  omega

theorem delta_end_multiplicity {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂]) :
    d.deltaPolynomial.rootMultiplicity (a : ℂ)=1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact delta_branch_multiplicity h 0
  · exact delta_branch_multiplicity h 1
  · exact delta_branch_multiplicity h 3
  · exact delta_branch_multiplicity h 5
  · exact delta_branch_multiplicity h 7
  · exact delta_branch_multiplicity h 8

#print axioms other_roots_simple_of_discriminant_first
#print axioms delta_end_multiplicity

theorem physical_end_first_nonzero {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂]) :
    (familyDiscriminant (physicalCoefficients d)).derivative.eval (a : ℂ) ≠ 0 := by
  obtain ⟨ha0,ha1,ham⟩ := simple_end_away_marks e a ha
  have hd := derivative_nonzero_of_multiplicity_one d.deltaPolynomial (a : ℂ)
    (delta_nonzero h) (delta_end_multiplicity h a ha)
  rw [physicalDiscriminant_factor,Polynomial.derivative_mul]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,delta_end_root h a ha,mul_zero,zero_add]
  apply mul_ne_zero _ hd
  have h0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have h1 : (a : ℂ) ≠ 1 := by exact_mod_cast ha1
  have hm : (a : ℂ) ≠ -1 := by exact_mod_cast ham
  have hp : (a : ℂ)+1 ≠ 0 := by intro he; apply hm; linear_combination he
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1))) hp

theorem simple_end_other_roots_simple {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂])
    (y : ℂ) (hG : d.G y a=0) (hGy : d.Gy y a=0)
    {v : ℂ} (hv : v ≠ y) (hroot : d.G v a=0) : d.Gy v a ≠ 0 := by
  have hF : quarticFamily (physicalCoefficients d) = d.GPolynomial := funext (physicalFamily_eq d)
  change (d.GPolynomial a).derivative.eval v ≠ 0
  rw [← physicalFamily_eq d a]
  exact other_roots_simple_of_discriminant_first (physicalCoefficients d) a y
    (by rw [hF]; exact hG) (by rw [hF]; exact hGy) (physical_end_first_nonzero h a ha)
    v hv (by rw [hF]; exact hroot)

theorem quartic_derivative_conjugation {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    star (d.Gy y z)=d.Gy (star y) (star z) := by
  simp [AlgebraicData.Gy_formula,AlgebraicData.N2,AlgebraicData.N3,map_add,map_sub,map_mul,map_pow]

theorem simple_end_double_root_real {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (a : ℝ) (ha : a ∈ [e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂])
    (y : ℂ) (hG : d.G y a=0) (hGy : d.Gy y a=0) : star y=y := by
  have hGs : d.G (star y) a=0 := by
    have he := congrArg star hG
    rw [quartic_conjugation] at he
    simpa only [Complex.star_def,Complex.conj_ofReal,map_zero] using he
  have hGys : d.Gy (star y) a=0 := by
    have he := congrArg star hGy
    rw [quartic_derivative_conjugation] at he
    simpa only [Complex.star_def,Complex.conj_ofReal,map_zero] using he
  by_contra hn
  exact simple_end_other_roots_simple h a ha y hG hGy hn hGs hGys

#print axioms physical_end_first_nonzero
#print axioms simple_end_double_root_real

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
