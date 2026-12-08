module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.CompileSound
public import Mathlib.Tactic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

private theorem term_denominator_divides (raw : List RationalTerm) (m : RationalTerm)
    (hm : m ∈ raw) : m.denominator ∣ (raw.map RationalTerm.denominator).prod := by
  induction raw with
  | nil => simp at hm
  | cons a raw ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hm) _

private theorem cleared_coefficient (raw : List RationalTerm) (m : RationalTerm)
    (hm : m ∈ raw) (hD : 0 < (raw.map RationalTerm.denominator).prod)
    (hmden : 0 < m.denominator) :
    GaussianInt.toComplex (m.numerator *
      (((raw.map RationalTerm.denominator).prod / m.denominator : ℕ) : GaussianInt)) /
      ((raw.map RationalTerm.denominator).prod : ℂ) =
      GaussianInt.toComplex m.numerator / (m.denominator : ℂ) := by
  let D := (raw.map RationalTerm.denominator).prod
  have hdiv : m.denominator ∣ D := term_denominator_divides raw m hm
  have hd0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  have hm0 : (m.denominator : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmden)
  have hmul : ((D / m.denominator : ℕ) : ℂ) * (m.denominator : ℂ) = (D : ℂ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdiv]
  simp only [map_mul, map_natCast]
  apply (div_eq_div_iff hd0 hm0).mpr
  calc
    GaussianInt.toComplex m.numerator * ((D / m.denominator : ℕ) : ℂ) * (m.denominator : ℂ) =
        GaussianInt.toComplex m.numerator *
          (((D / m.denominator : ℕ) : ℂ) * (m.denominator : ℂ)) := mul_assoc _ _ _
    _ = GaussianInt.toComplex m.numerator * (D : ℂ) := by rw [hmul]

/-- Specialization and common-denominator clearing preserve the entire polynomial,
for every finite parameter list and every pair of t,y arguments. -/
theorem specializePolynomial_value {n : ℕ} (xd : Fin n → ℚ) (p : List (Term n))
    (t : ℝ) (y : ℂ) :
    ((specializePolynomial xd p).terms.map fun m =>
      (GaussianInt.toComplex m.coefficient / ((specializePolynomial xd p).denominator : ℂ)) *
        (t : ℂ)^m.tDegree * y^m.yDegree).sum =
      polyVal p (fun k => (xd k : ℝ)) t y := by
  have hD := specializePolynomial_positive xd p
  have hcleared :
      ((specializePolynomial xd p).terms.map fun m =>
        (GaussianInt.toComplex m.coefficient / ((specializePolynomial xd p).denominator : ℂ)) *
          (t : ℂ)^m.tDegree * y^m.yDegree).sum =
      (p.map fun m =>
        (GaussianInt.toComplex (specializeTerm xd m).numerator /
          ((specializeTerm xd m).denominator : ℂ)) * (t : ℂ)^m.i * y^m.j).sum := by
    unfold specializePolynomial
    dsimp only
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro m hm
    have hmem : specializeTerm xd m ∈ p.map (specializeTerm xd) :=
      List.mem_map.mpr ⟨m, hm, rfl⟩
    have hcc := cleared_coefficient (p.map (specializeTerm xd)) (specializeTerm xd m)
      hmem hD (specializeTerm_positive xd m)
    simp only [List.map_map, Function.comp_def] at hcc
    rw [hcc]
    rfl
  rw [hcleared]
  unfold polyVal
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  rw [specializeTerm_value]
  simp only [Complex.ofReal_ratCast]

#print axioms specializePolynomial_value

end CatalanCore.Uniform.Decay.Machine.Fast.Packing

