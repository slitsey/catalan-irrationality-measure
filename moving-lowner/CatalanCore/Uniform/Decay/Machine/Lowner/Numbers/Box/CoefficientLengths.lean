module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLoop

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists
open SolveAux

 theorem length_add {n : ℕ} (p q : CoefficientPolynomial n) :
    (CoefficientPolynomial.add p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [CoefficientPolynomial.add]
  | cons a p ih =>
    cases q with
    | nil => simp [CoefficientPolynomial.add]
    | cons b q => simp only [CoefficientPolynomial.add,List.length_cons,ih]; omega

 theorem length_mul_le {n : ℕ} (p q : CoefficientPolynomial n) (hq : 0<q.length) :
    (CoefficientPolynomial.mul p q).length≤p.length+q.length-1 := by
  induction p with
  | nil => simp [CoefficientPolynomial.mul]
  | cons a p ih =>
    simp only [CoefficientPolynomial.mul,length_add,CoefficientPolynomial.scale,List.length_map,List.length_cons]
    cases p with
    | nil => simp [CoefficientPolynomial.mul]; omega
    | cons b p => simp only [List.length_cons] at ih ⊢; omega

 theorem length_embed {n : ℕ} (p : List ℚ) : (RationalPolynomial.embed p : CoefficientPolynomial n).length=p.length := by simp [RationalPolynomial.embed]

 theorem delta_length_bound (f : GeometryFormat) : f.delta.length≤2*f.degreeN-3 := by
  have hn : 4≤f.degreeN := by
    have he := f.enough
    unfold GeometryFormat.degreeN at *
    split_ifs at he <;> omega
  have hp : 0<f.freePolynomial.length := by
    simp only [GeometryFormat.freePolynomial,List.length_ofFn,GeometryFormat.freeN]
    omega
  have hc := length_mul_le (RationalPolynomial.embed f.topN) f.freePolynomial hp
  have hf := length_mul_le f.freePolynomial f.freePolynomial hp
  have ht : (RationalPolynomial.embed f.topN : CoefficientPolynomial f.unknownCount).length=f.degreeN+1 := by
    simp [RationalPolynomial.embed,GeometryFormat.topN]
  have hl : f.freePolynomial.length=f.degreeN-3 := by
    simp [GeometryFormat.freePolynomial,GeometryFormat.freeN]
  simp only [GeometryFormat.delta,length_add,CoefficientPolynomial.scale,List.length_map,
    length_embed,List.length_take]
  rw [ht] at hc
  rw [hl] at hc hf
  omega

 theorem divisionRun_quotient_length {n : ℕ} (d : CoefficientPolynomial n) (degree k : ℕ)
    (q r : CoefficientPolynomial n) : (divisionRun d degree k (q,r)).1.length=q.length := by
  induction k generalizing q r with
  | zero => rfl
  | succ k ih =>
    have hh := ih (divisionStep d degree (q,r) k).1 (divisionStep d degree (q,r) k).2
    simpa only [divisionRun,divisionStep,List.length_set] using hh

 theorem divideMonic_quotient_length {n : ℕ} (p d : CoefficientPolynomial n) (degree : ℕ) :
    (CoefficientPolynomial.divideMonic p d degree).1.length=p.length-degree := by
  change ((List.range (p.length-degree)).reverse.foldl (divisionStep d degree)
    (List.replicate (p.length-degree) ComplexScalar.zero,p)).1.length=p.length-degree
  rw [←divisionRun_eq_fold,divisionRun_quotient_length,List.length_replicate]

 theorem geometry_quotient_length (f : GeometryFormat) : f.quotientRemainder.1.length≤3 := by
  rw [GeometryFormat.quotientRemainder,divideMonic_quotient_length]
  have hh := delta_length_bound f
  have hn : 4≤f.degreeN := by
    have he := f.enough
    unfold GeometryFormat.degreeN at *
    split_ifs at he <;> omega
  unfold GeometryFormat.divisorDegree
  omega

 theorem evalComplex_quadratic {n : ℕ} (p : CoefficientPolynomial n) (hp : p.length≤3)
    (x : Fin n→ℝ) (z : ℂ) : p.evalComplex x z=
      (p.getD 0 ComplexScalar.zero).eval x+z*(p.getD 1 ComplexScalar.zero).eval x+
        z^2*(p.getD 2 ComplexScalar.zero).eval x := by
  cases p with
  | nil => simp [CoefficientPolynomial.evalComplex]
  | cons a p => cases p with
    | nil => simp [CoefficientPolynomial.evalComplex]
    | cons b p => cases p with
      | nil => simp [CoefficientPolynomial.evalComplex] <;> ring
      | cons c p => cases p with
        | nil => simp [CoefficientPolynomial.evalComplex] <;> ring
        | cons d p => simp only [List.length_cons] at hp; omega

#print axioms delta_length_bound
#print axioms geometry_quotient_length
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.DivisionLists

