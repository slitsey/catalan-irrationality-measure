module

public import CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Period.Preconditioned

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve.IntegerSystem

theorem rowCheck_spec (S delta r qNum qDen : ℤ) (a : List ℤ)
    (columns : List (ℤ × List Bounds)) (centre parameter : List Bounds)
    (checked : rowCheck S delta r qNum qDen a columns centre parameter = true) :
    0 < S ∧ 0 < delta ∧ 0 < r ∧ 0 ≤ qNum ∧ qNum < qDen ∧
      qDen*(errorMass a columns : ℤ) ≤ qNum*S*S ∧
      (magnitude (intervalDot a centre) : ℤ)*S +
        (magnitude (intervalDot a parameter) : ℤ)*delta +
        (errorMass a columns : ℤ)*r*delta < r*delta*S*S := by
  simpa only [rowCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using checked

theorem dot_ofFn {n : ℕ} (a b : Fin n → ℤ) :
    dot (List.ofFn a) (List.ofFn b) = ∑ i, a i*b i := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ]
    rw [ih]

theorem intervalDot_sound (a : List ℤ) (bounds : List Bounds) (xs : List ℝ)
    (hb : List.Forall₂ (fun (b : Bounds) (x : ℝ) =>
      (b.1 : ℝ) ≤ x ∧ x ≤ (b.2 : ℝ)) bounds xs) :
    ((intervalDot a bounds).1 : ℝ) ≤ ListPolynomial.linearValue a xs ∧
      ListPolynomial.linearValue a xs ≤ ((intervalDot a bounds).2 : ℝ) := by
  induction a generalizing bounds xs with
  | nil => simp [intervalDot, ListPolynomial.linearValue]
  | cons c a ih =>
    cases hb with
    | nil => simp [intervalDot, ListPolynomial.linearValue]
    | @cons b x bounds xs hx ht =>
      have hh := ih bounds xs ht
      by_cases hc : 0 ≤ c
      · have hc' : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        simp only [intervalDot, hc, ↓reduceIte, ListPolynomial.linearValue,
          Int.cast_add, Int.cast_mul]
        constructor <;> nlinarith [hx.1,hx.2,hh.1,hh.2]
      · have hc' : (c : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hc)
        simp only [intervalDot, hc, ↓reduceIte, ListPolynomial.linearValue,
          Int.cast_add, Int.cast_mul]
        constructor <;> nlinarith [hx.1,hx.2,hh.1,hh.2]

theorem magnitude_bound (b : Bounds) {x : ℝ}
    (hx : (b.1 : ℝ) ≤ x ∧ x ≤ (b.2 : ℝ)) : |x| ≤ (magnitude b : ℝ) := by
  have hl : |(b.1 : ℝ)| ≤ (magnitude b : ℝ) := by
    simpa only [magnitude, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs] using
      (le_max_left (|(b.1 : ℝ)|) (|(b.2 : ℝ)|))
  have hu : |(b.2 : ℝ)| ≤ (magnitude b : ℝ) := by
    simpa only [magnitude, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs] using
      (le_max_right (|(b.1 : ℝ)|) (|(b.2 : ℝ)|))
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (b.1 : ℝ)]
  · exact hx.2.trans ((le_abs_self _).trans hu)

/-- Clear the single common scale in the preconditioned inequalities. -/
theorem normalized_inequalities (S delta r qNum qDen f slope row : ℤ)
    (hS : 0<S) (hd : 0<delta) (hr : 0<r) (hq0 : 0≤qNum) (hq1 : qNum<qDen)
    (hrow : qDen*row ≤ qNum*S*S)
    (hstrict : f*S+slope*delta+row*r*delta < r*delta*S*S) :
    0 ≤ (qNum : ℝ)/(qDen : ℝ) ∧ (qNum : ℝ)/(qDen : ℝ) < 1 ∧
      (row : ℝ)/(S : ℝ)^2 ≤ (qNum : ℝ)/(qDen : ℝ) ∧
      (((f : ℝ)*(S : ℝ)+(slope : ℝ)*(delta : ℝ))/(S : ℝ)^3) /
        ((r : ℝ)*(delta : ℝ)/(S : ℝ)) + (row : ℝ)/(S : ℝ)^2 < 1 := by
  have hS' : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hd' : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hd
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hq0' : (0 : ℝ) ≤ (qNum : ℝ) := by exact_mod_cast hq0
  have hq1' : (qNum : ℝ) < (qDen : ℝ) := by exact_mod_cast hq1
  have hqDen : (0 : ℝ) < (qDen : ℝ) := lt_of_le_of_lt hq0' hq1'
  refine ⟨div_nonneg hq0' hqDen.le, (div_lt_one hqDen).mpr hq1', ?_, ?_⟩
  · apply (div_le_div_iff₀ (pow_pos hS' 2) hqDen).mpr
    have hb : (qDen : ℝ)*(row : ℝ) ≤ (qNum : ℝ)*(S : ℝ)*(S : ℝ) := by
      exact_mod_cast hrow
    nlinarith
  · have he : (((f : ℝ)*(S : ℝ)+(slope : ℝ)*(delta : ℝ))/(S : ℝ)^3) /
        ((r : ℝ)*(delta : ℝ)/(S : ℝ)) + (row : ℝ)/(S : ℝ)^2 =
        ((f : ℝ)*(S : ℝ)+(slope : ℝ)*(delta : ℝ)+(row : ℝ)*(r : ℝ)*(delta : ℝ)) /
          ((r : ℝ)*(delta : ℝ)*(S : ℝ)^2) := by
      field_simp
      <;> ring
    rw [he]
    apply (div_lt_one (mul_pos (mul_pos hr' hd') (pow_pos hS' 2))).mpr
    have hb : (f : ℝ)*(S : ℝ)+(slope : ℝ)*(delta : ℝ)+(row : ℝ)*(r : ℝ)*(delta : ℝ) <
        (r : ℝ)*(delta : ℝ)*(S : ℝ)*(S : ℝ) := by exact_mod_cast hstrict
    nlinarith

#print axioms rowCheck_spec
#print axioms dot_ofFn
#print axioms intervalDot_sound
#print axioms magnitude_bound
#print axioms normalized_inequalities

end CatalanCore.Uniform.Root.G239.Curve.IntegerSystem
