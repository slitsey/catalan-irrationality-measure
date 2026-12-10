module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
open SolveAux Polynomial

 theorem interpret_linear {n : ℕ} (j : Fin n) (x : Fin n→ℝ) :
    interpret [ComplexScalar.neg (ComplexScalar.parameter j),ComplexScalar.constant 1 0] x=
      X-C (x j : ℂ) := by
  simp [interpret_cons,interpret_nil,ComplexScalar.parameter,ComplexScalar.neg,ComplexScalar.constant,ComplexScalar.eval,Scalar.eval,Expr.value]
  ring

 theorem interpret_monic_tail {n : ℕ} (p : CoefficientPolynomial n) (x : Fin n→ℝ) :
    (interpret (p++[ComplexScalar.constant 1 0]) x).Monic ∧
      (interpret (p++[ComplexScalar.constant 1 0]) x).natDegree=p.length := by
  have he : interpret (p++[ComplexScalar.constant 1 0]) x=interpret p x+X^p.length := by
    rw [interpret_append]
    simp [interpret_cons,interpret_nil]
  have hc : (interpret (p++[ComplexScalar.constant 1 0]) x).coeff p.length=1 := by
    rw [he,coeff_add,interpret_coeff_above p x p.length le_rfl,coeff_X_pow_self,zero_add]
  have hb : ∀i,p.length < i → (interpret (p++[ComplexScalar.constant 1 0]) x).coeff i=0 := by
    intro i hi
    rw [he,coeff_add,interpret_coeff_above p x i hi.le,coeff_X_pow]
    simp [ne_of_gt hi]
  let m : MonicDegreeEq ℂ p.length := ⟨_,hc,hb⟩
  exact ⟨m.monic,m.natDegree⟩

 theorem real_factor_fold {n : ℕ} (js : List (Fin n)) (p : CoefficientPolynomial n) (x : Fin n→ℝ) :
    interpret (js.foldl (fun a j=>CoefficientPolynomial.mul a
      [ComplexScalar.neg (ComplexScalar.parameter j),ComplexScalar.constant 1 0]) p) x=
      interpret p x*(js.map (fun j=>X-C (x j : ℂ))).prod := by
  induction js generalizing p with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons,ih,interpret_mul,interpret_linear,List.map_cons,List.prod_cons]
    ring

 theorem linear_product_monic_degree {n : ℕ} (js : List (Fin n)) (x : Fin n→ℝ) :
    ((js.map (fun j=>X-C (x j : ℂ))).prod).Monic ∧
      ((js.map (fun j=>X-C (x j : ℂ))).prod).natDegree=js.length := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    refine ⟨(monic_X_sub_C _).mul ih.1,?_⟩
    rw [natDegree_mul (X_sub_C_ne_zero _) ih.1.ne_zero,natDegree_X_sub_C,ih.2]
    omega

 theorem geometry_H_monic_degree (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) :
    (interpret f.H x).Monic ∧ (interpret f.H x).natDegree=f.fullHDegree := by
  let base : CoefficientPolynomial f.unknownCount :=
    (List.ofFn (fun j : Fin f.degreeH=>ComplexScalar.parameter (f.hIndex j)))++[ComplexScalar.constant 1 0]
  have hb := interpret_monic_tail (List.ofFn (fun j : Fin f.degreeH=>ComplexScalar.parameter (f.hIndex j))) x
  simp only [List.length_ofFn] at hb
  cases ho : f.openedProbe with
  | true => simpa only [GeometryFormat.H,ho,ite_true,GeometryFormat.fullHDegree,add_zero] using hb
  | false =>
    have he : interpret f.H x=(X-C (x f.firstProbe : ℂ))*interpret base x := by
      simp only [GeometryFormat.H,ho,Bool.false_eq_true,ite_false,interpret_mul,interpret_linear,base]
    rw [he]
    refine ⟨(monic_X_sub_C _).mul hb.1,?_⟩
    rw [natDegree_mul (X_sub_C_ne_zero _) hb.1.ne_zero,natDegree_X_sub_C,hb.2]
    simp only [GeometryFormat.fullHDegree,ho,Bool.false_eq_true,ite_false]
    omega

 theorem geometry_realFactor_monic_degree (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) :
    (interpret f.realFactor x).Monic ∧ (interpret f.realFactor x).natDegree=f.branchIndices.length := by
  have he : interpret f.realFactor x=(f.branchIndices.map (fun j=>X-C (x j : ℂ))).prod := by
    rw [GeometryFormat.realFactor,real_factor_fold]
    simp [interpret_cons,interpret_nil]
  rw [he]
  exact linear_product_monic_degree f.branchIndices x

 theorem geometry_divisor_degree_count (f : GeometryFormat) :
    2*f.fullHDegree+f.branchIndices.length=f.divisorDegree := by
  have he := f.enough
  have hl : f.branchIndices.length=
      (if f.oldBand then f.oldCount else 0)+(if f.openedProbe then f.probeCount else 0) := by
    unfold GeometryFormat.branchIndices
    rw [List.length_append]
    congr 1 <;> split_ifs <;> simp
  rw [hl]
  unfold GeometryFormat.fullHDegree GeometryFormat.degreeH GeometryFormat.divisorDegree
    GeometryFormat.oldCount GeometryFormat.probeCount GeometryFormat.bandBit GeometryFormat.probeBit
    GeometryFormat.degreeN at *
  cases hb : f.oldBand <;> cases hp : f.openedProbe <;>
    simp [hb,hp] at * <;> omega
 theorem geometry_divisor_monic_degree (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) :
    (interpret f.divisor x).Monic ∧ (interpret f.divisor x).natDegree=f.divisorDegree := by
  have hh := geometry_H_monic_degree f x
  have hr := geometry_realFactor_monic_degree f x
  have hp : interpret (CoefficientPolynomial.pow f.H 2) x=(interpret f.H x)^2 := by
    apply Polynomial.funext
    intro z
    simp only [interpret_eval,CoefficientPolynomial.evalComplex_pow,eval_pow]
  rw [GeometryFormat.divisor,interpret_mul,hp]
  refine ⟨(hh.1.pow 2).mul hr.1,?_⟩
  rw [natDegree_mul (pow_ne_zero 2 hh.1.ne_zero) hr.1.ne_zero,natDegree_pow,hh.2,hr.2]
  exact geometry_divisor_degree_count f

 theorem geometry_divisor_coefficients (f : GeometryFormat) (x : Fin f.unknownCount→ℝ) :
    (interpret f.divisor x).coeff f.divisorDegree=1 ∧
      ∀i,f.divisorDegree < i → (interpret f.divisor x).coeff i=0 := by
  have h := geometry_divisor_monic_degree f x
  exact (MonicDegreeEq.mk _ h.1 h.2).property

#print axioms geometry_divisor_coefficients
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists



