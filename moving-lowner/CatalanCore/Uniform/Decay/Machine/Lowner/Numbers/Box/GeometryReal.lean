module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.RealCoefficients

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
open SolveAux Complex

 theorem RealAt_embed {n : ℕ} (p : List ℚ) (x : Fin n→ℝ) : RealAt (RationalPolynomial.embed p) x := by
  intro a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  exact real_constant q x

 theorem geometry_free_real (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) : RealAt f.freePolynomial x := by
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact real_parameter _ x

 theorem geometry_H_real (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) : RealAt f.H x := by
  have hb : RealAt ((List.ofFn (fun j : Fin f.degreeH=>ComplexScalar.parameter (f.hIndex j)))++[ComplexScalar.constant 1 0]) x := by
    apply RealAt_append
    · intro a ha
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
      exact real_parameter _ x
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst a
      exact real_constant 1 x
  have hl : RealAt [ComplexScalar.neg (ComplexScalar.parameter f.firstProbe),ComplexScalar.constant 1 0] x := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact real_neg (real_parameter _ x)
    · exact real_constant 1 x
  unfold GeometryFormat.H
  split_ifs
  · exact hb
  · exact RealAt_mul hl hb

 theorem real_factor_fold_real {n : ℕ} (js : List (Fin n)) (p : CoefficientPolynomial n) (x : Fin n→ℝ)
    (hp : RealAt p x) : RealAt (js.foldl (fun a j=>CoefficientPolynomial.mul a
      [ComplexScalar.neg (ComplexScalar.parameter j),ComplexScalar.constant 1 0]) p) x := by
  induction js generalizing p with
  | nil => exact hp
  | cons j js ih =>
    apply ih
    apply RealAt_mul hp
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact real_neg (real_parameter j x)
    · exact real_constant 1 x

 theorem geometry_realFactor_real (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) : RealAt f.realFactor x := by
  apply real_factor_fold_real
  intro a ha
  simp only [List.mem_singleton] at ha
  subst a
  exact real_constant 1 x

 theorem geometry_divisor_real (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) : RealAt f.divisor x :=
  RealAt_mul (RealAt_pow (geometry_H_real f x) 2) (geometry_realFactor_real f x)

 theorem geometry_delta_real (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) : RealAt f.delta x :=
  RealAt_add (RealAt_embed _ x) (RealAt_add
    (RealAt_scale (real_constant 2 x) (RealAt_mul (RealAt_embed _ x) (geometry_free_real f x)))
    (RealAt_mul (geometry_free_real f x) (geometry_free_real f x)))

 theorem geometry_quotient_remainder_real (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) :
    RealAt f.quotientRemainder.1 x ∧ RealAt f.quotientRemainder.2 x :=
  RealAt_divideMonic f.delta f.divisor f.divisorDegree x (geometry_delta_real f x) (geometry_divisor_real f x)

 theorem real_coefficient_eq_re {n : ℕ} {a : ComplexScalar n} {x : Fin n→ℝ} (ha : (a.eval x).im=0) :
    a.eval x=(a.re.eval x : ℂ) := by
  apply Complex.ext
  · simp [ComplexScalar.eval]
  · simp [ha]

#print axioms geometry_quotient_remainder_real
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
