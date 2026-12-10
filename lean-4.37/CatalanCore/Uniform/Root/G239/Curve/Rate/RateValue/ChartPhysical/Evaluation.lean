module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartScalarLists
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem chart_horner_sum_zipIdx (p : List ℂ) (z : ℂ) (n : ℕ) :
    ((p.zipIdx n).map (fun ci => ci.1*z^ci.2)).sum=z^n*(hornerPolynomial p).eval z := by
  induction p generalizing n with
  | nil => simp [hornerPolynomial]
  | cons a p ih =>
    simp only [List.zipIdx_cons,List.map_cons,List.sum_cons,hornerPolynomial,eval_add,eval_C,eval_mul,eval_X]
    rw [ih,pow_succ]
    ring

theorem chart_homogeneous_term (c Z Q : ℂ) (hQ : Q ≠ 0) (d i : ℕ) (hi : i≤d) :
    c*(Z^i*Q^(d-i))=Q^d*(c*(Z/Q)^i) := by
  have hp : Q^(d-i)*Q^i=Q^d := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [div_pow]
  field_simp [hQ]
  linear_combination c*Z^i*hp

theorem scalar_homogeneous_evaluation (bases : Powers) (x Z Q : ℂ) (hQ : Q ≠ 0)
    (degree : ℕ) (cs : List (List ℂ)) (hcs : ∀ row ∈ cs, row.length≤degree+1) :
    homogeneous (scalarOperations bases x) Z Q degree cs=
      cs.map (fun row => Q^degree*(hornerPolynomial row).eval (Z/Q)) := by
  unfold homogeneous
  apply List.map_congr_left
  intro row hrow
  simp only [scalarOperations,Operations.integer,Powers.value,GaussianInt.toComplex_def',Int.cast_zero,zero_mul,zero_add,zero_div,← List.sum_eq_foldr]
  change (((row.zipIdx).map (fun ci => ci.1*
    ((scalarPowers (scalarOperations bases x) Z degree).getD ci.2 0*
      (scalarPowers (scalarOperations bases x) Q degree).getD (degree-ci.2) 0))).sum)=_
  have he : ∀ ci ∈ row.zipIdx, ci.1*
      ((scalarPowers (scalarOperations bases x) Z degree).getD ci.2 0*
        (scalarPowers (scalarOperations bases x) Q degree).getD (degree-ci.2) 0)=
      Q^degree*(ci.1*(Z/Q)^ci.2) := by
    intro ci hci
    have hi := List.snd_lt_of_mem_zipIdx hci
    have hid : ci.2≤degree := by have hh := hcs row hrow; omega
    rw [scalar_scalarPowers bases x Z degree ci.2 hid,
      scalar_scalarPowers bases x Q degree (degree-ci.2) (Nat.sub_le _ _)]
    exact chart_homogeneous_term _ Z Q hQ degree ci.2 hid
  rw [List.map_congr_left he,List.sum_map_mul_left,chart_horner_sum_zipIdx]
  simp

#print axioms scalar_homogeneous_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source