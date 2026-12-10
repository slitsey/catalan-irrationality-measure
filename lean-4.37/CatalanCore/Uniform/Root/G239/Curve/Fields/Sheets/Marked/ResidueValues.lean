module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.FiniteResidues
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityResidues
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Complex Polynomial CatalanMeasure.Parametric

theorem finite_polynomial_at_pole {P : Parameters} (d : AlgebraicData P) (b : Bool) (c : ℂ) :
    (finitePolePolynomial d b (finitePole b)).eval c =
      (if b then 2 else -1)*c*(c-(if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ)))^2*
        (c+(if b then (AlgebraicData.b2 P : ℂ) else (AlgebraicData.b1 P : ℂ))) := by
  cases b <;>
    norm_num [finitePolePolynomial,finitePole,AlgebraicData.zeroPolynomial,AlgebraicData.onePolynomial,
      AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.A0,AlgebraicData.A1,AlgebraicData.B0,AlgebraicData.B1]
  all_goals push_cast; ring

theorem finite_residue_values {P : Parameters} (d : AlgebraicData P) (b : Bool) {c : ℂ}
    (hc : (finitePolePolynomial d b (finitePole b)).IsRoot c) :
    c=0 ∨ c=(if b then (AlgebraicData.a2 P : ℂ)/2 else -(AlgebraicData.a3 P : ℂ)) ∨
      c= -(if b then (AlgebraicData.b2 P : ℂ) else (AlgebraicData.b1 P : ℂ)) := by
  change (finitePolePolynomial d b (finitePole b)).eval c = 0 at hc
  rw [finite_polynomial_at_pole] at hc
  have hn : (if b then (2 : ℂ) else -1) ≠ 0 := by cases b <;> norm_num
  simpa only [mul_eq_zero,hn,false_or,pow_eq_zero_iff (by decide : 2 ≠ 0),sub_eq_zero,
    add_eq_zero_iff_eq_neg,or_assoc] using hc

theorem infinity_polynomial_at_zero {P : Parameters} (d : AlgebraicData P) (hn : P.n0 ≠ 0) (c : ℂ) :
    (d.infinityPolynomial 0).eval c = c*(c+(AlgebraicData.a1 P : ℂ))*(c+(AlgebraicData.beta P : ℂ))^2 := by
  have hnR : (P.n0 : ℝ) ≠ 0 := by exact_mod_cast hn
  norm_num [AlgebraicData.infinityPolynomial,AlgebraicData.A3,AlgebraicData.B4,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.beta,AlgebraicData.b1,AlgebraicData.b2]
  push_cast
  field_simp
  <;> ring

theorem infinity_residue_values {P : Parameters} (d : AlgebraicData P) (hn : P.n0 ≠ 0) {c : ℂ}
    (hc : (d.infinityPolynomial 0).IsRoot c) :
    c=0 ∨ c= -(AlgebraicData.a1 P : ℂ) ∨ c= -(AlgebraicData.beta P : ℂ) := by
  change (d.infinityPolynomial 0).eval c = 0 at hc
  rw [infinity_polynomial_at_zero d hn] at hc
  simpa only [mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),add_eq_zero_iff_eq_neg,or_assoc] using hc
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
