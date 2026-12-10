module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.CharZero

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open scoped BigOperators

/-- Variables retained by elimination. The distinguished variable is the abscissa. -/
abbrev CandidateKept (n : ℕ) := Option (Fin n)

/-- The other variables are algebraic coordinates of the selected branch. -/
abbrev CandidateVariable (n m : ℕ) := CandidateKept n ⊕ Fin m

/-- An exact rational monomial with its exponent on every variable. -/
structure CandidateMonomial (σ : Type) where
  coeff : ℚ
  powers : σ → ℕ

abbrev CandidatePolynomial (σ : Type) := List (CandidateMonomial σ)

namespace CandidatePolynomial

def one (σ : Type) : CandidatePolynomial σ := [⟨1, fun _ ↦ 0⟩]

def neg {σ : Type} (p : CandidatePolynomial σ) : CandidatePolynomial σ :=
  p.map fun t ↦ ⟨-t.coeff, t.powers⟩

def mulMonomial {σ : Type} (t u : CandidateMonomial σ) : CandidateMonomial σ :=
  ⟨t.coeff * u.coeff, fun i ↦ t.powers i + u.powers i⟩

def mul {σ : Type} (p q : CandidatePolynomial σ) : CandidatePolynomial σ :=
  match p with
  | [] => []
  | t :: rest => q.map (mulMonomial t) ++ mul rest q

def product {σ : Type} : List (CandidatePolynomial σ) → CandidatePolynomial σ
  | [] => one σ
  | p :: rest => mul p (product rest)

def sum {σ : Type} : List (CandidatePolynomial σ) → CandidatePolynomial σ
  | [] => []
  | p :: rest => p ++ sum rest

def extend {σ τ : Type} (p : CandidatePolynomial σ) : CandidatePolynomial (σ ⊕ τ) :=
  p.map fun t ↦ ⟨t.coeff, Sum.elim t.powers (fun _ ↦ 0)⟩

/-- Combine a term with an identical exponent vector and remove zero coefficients.
The ordering of the output is immaterial for the empty-list test. -/
def insert {σ : Type} [Fintype σ] (t : CandidateMonomial σ) :
    CandidatePolynomial σ → CandidatePolynomial σ
  | [] => if t.coeff = 0 then [] else [t]
  | u :: rest =>
      if t.powers = u.powers then
        if t.coeff + u.coeff = 0 then rest else ⟨t.coeff + u.coeff, t.powers⟩ :: rest
      else u :: insert t rest

def normalize {σ : Type} [Fintype σ] : CandidatePolynomial σ → CandidatePolynomial σ
  | [] => []
  | t :: rest => insert t (normalize rest)

noncomputable def evalMonomial {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (t : CandidateMonomial σ) : R :=
  scalar t.coeff * ∏ i, value i ^ t.powers i

/-- Semantic evaluation is separate from the executable rational checker. -/
noncomputable def eval {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (p : CandidatePolynomial σ) : R :=
  (p.map (evalMonomial scalar value)).sum

private theorem eval_append {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (p q : CandidatePolynomial σ) :
    eval scalar value (p ++ q) = eval scalar value p + eval scalar value q := by
  simp [eval]

private theorem eval_neg {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (p : CandidatePolynomial σ) :
    eval scalar value (neg p) = -eval scalar value p := by
  induction p with
  | nil => simp [neg, eval]
  | cons t p ih =>
      change evalMonomial scalar value ⟨-t.coeff, t.powers⟩ +
        eval scalar value (neg p) = -(evalMonomial scalar value t + eval scalar value p)
      rw [ih]
      simp [evalMonomial, add_comm]

private theorem eval_mulMonomial {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (t u : CandidateMonomial σ) :
    evalMonomial scalar value (mulMonomial t u) =
      evalMonomial scalar value t * evalMonomial scalar value u := by
  simp only [evalMonomial, mulMonomial, map_mul, pow_add, Finset.prod_mul_distrib]
  ac_rfl

private theorem eval_mul_row {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (t : CandidateMonomial σ) (q : CandidatePolynomial σ) :
    eval scalar value (q.map (mulMonomial t)) =
      evalMonomial scalar value t * eval scalar value q := by
  induction q with
  | nil => simp [eval]
  | cons u q ih =>
      change evalMonomial scalar value (mulMonomial t u) +
        eval scalar value (q.map (mulMonomial t)) =
          evalMonomial scalar value t * (evalMonomial scalar value u + eval scalar value q)
      rw [eval_mulMonomial, ih, mul_add]

theorem eval_mul {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (p q : CandidatePolynomial σ) :
    eval scalar value (mul p q) = eval scalar value p * eval scalar value q := by
  induction p with
  | nil => simp [mul, eval]
  | cons t p ih =>
      change eval scalar value (q.map (mulMonomial t) ++ mul p q) =
        (evalMonomial scalar value t + eval scalar value p) * eval scalar value q
      rw [eval_append, eval_mul_row, ih, add_mul]

theorem eval_product {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (ps : List (CandidatePolynomial σ)) :
    eval scalar value (product ps) = (ps.map (eval scalar value)).prod := by
  induction ps with
  | nil => simp [product, one, eval, evalMonomial]
  | cons p ps ih =>
      change eval scalar value (mul p (product ps)) =
        eval scalar value p * (ps.map (eval scalar value)).prod
      rw [eval_mul, ih]

theorem eval_sum {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (ps : List (CandidatePolynomial σ)) :
    eval scalar value (sum ps) = (ps.map (eval scalar value)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change eval scalar value (p ++ sum ps) =
        eval scalar value p + (ps.map (eval scalar value)).sum
      rw [eval_append, ih]

theorem eval_extend {σ τ R : Type} [Fintype σ] [Fintype τ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (extra : τ → R) (p : CandidatePolynomial σ) :
    eval scalar (Sum.elim value extra) (extend p) = eval scalar value p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
      change evalMonomial scalar (Sum.elim value extra)
        ⟨t.coeff, Sum.elim t.powers (fun _ ↦ 0)⟩ +
        eval scalar (Sum.elim value extra) (extend p) =
        evalMonomial scalar value t + eval scalar value p
      rw [ih]
      simp [evalMonomial, Fintype.prod_sum_type]

private theorem eval_insert {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (t : CandidateMonomial σ) (p : CandidatePolynomial σ) :
    eval scalar value (insert t p) = evalMonomial scalar value t + eval scalar value p := by
  induction p with
  | nil =>
      by_cases h : t.coeff = 0 <;> simp [insert, h, eval, evalMonomial]
  | cons u p ih =>
      by_cases h : t.powers = u.powers
      · have hcombine : evalMonomial scalar value ⟨t.coeff + u.coeff, t.powers⟩ =
            evalMonomial scalar value t + evalMonomial scalar value u := by
          simp only [evalMonomial, map_add, add_mul, h]
        by_cases hc : t.coeff + u.coeff = 0
        · have hsum : evalMonomial scalar value t + evalMonomial scalar value u = 0 := by
            rw [← hcombine]
            simp [evalMonomial, hc]
          rw [insert, ite_eq_left h, ite_eq_left hc]
          change eval scalar value p =
            evalMonomial scalar value t + (evalMonomial scalar value u + eval scalar value p)
          rw [← add_assoc, hsum, zero_add]
        · rw [insert, ite_eq_left h, ite_eq_right hc]
          change evalMonomial scalar value ⟨t.coeff + u.coeff, t.powers⟩ + eval scalar value p =
            evalMonomial scalar value t + (evalMonomial scalar value u + eval scalar value p)
          rw [hcombine, add_assoc]
      · rw [insert, ite_eq_right h]
        change evalMonomial scalar value u + eval scalar value (insert t p) =
          evalMonomial scalar value t + (evalMonomial scalar value u + eval scalar value p)
        rw [ih, add_left_comm]

theorem eval_normalize {σ R : Type} [Fintype σ] [CommRing R] (scalar : ℚ →+* R)
    (value : σ → R) (p : CandidatePolynomial σ) :
    eval scalar value (normalize p) = eval scalar value p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
      change eval scalar value (insert t (normalize p)) =
        evalMonomial scalar value t + eval scalar value p
      rw [eval_insert, ih]

/-- Empty normalization of a difference proves equality under every exact valuation. -/
theorem eval_eq_of_normalize_difference {σ R : Type} [Fintype σ] [CommRing R]
    (scalar : ℚ →+* R) (value : σ → R) (p q : CandidatePolynomial σ)
    (h : normalize (p ++ neg q) = []) : eval scalar value p = eval scalar value q := by
  have he := eval_normalize scalar value (p ++ neg q)
  rw [h, eval_append, eval_neg] at he
  change 0 = eval scalar value p + -eval scalar value q at he
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he.symm)

theorem map_eval {σ R S : Type} [Fintype σ] [CommRing R] [CommRing S]
    (scalar : ℚ →+* R) (value : σ → R) (p : CandidatePolynomial σ) (f : R →+* S) :
    f (eval scalar value p) = eval (f.comp scalar) (fun i ↦ f (value i)) p := by
  induction p with
  | nil => exact map_zero f
  | cons t p ih =>
      change f (evalMonomial scalar value t + eval scalar value p) =
        evalMonomial (f.comp scalar) (fun i ↦ f (value i)) t +
        eval (f.comp scalar) (fun i ↦ f (value i)) p
      rw [map_add, ih]
      simp [evalMonomial, map_prod]

end CandidatePolynomial

/-- Polynomial equations after clearing the named nonzero denominators. -/
structure CandidateSystem (n m : ℕ) where
  equationCount : ℕ
  denominatorCount : ℕ
  equations : Fin equationCount → CandidatePolynomial (CandidateVariable n m)
  denominators : Fin denominatorCount → CandidatePolynomial (CandidateVariable n m)

def candidateKeptValues {n : ℕ} (θ : Fin n → ℝ) (t : ℝ) : CandidateKept n → ℝ :=
  fun i ↦ i.elim t θ

/-- Exact interpretation of the algebraic equations at a point of the lifted phase. -/
def CandidateSystem.Holds {n m : ℕ} (S : CandidateSystem n m)
    (θ : Fin n → ℝ) (t : ℝ) (y : Fin m → ℝ) : Prop :=
  let f := CandidatePolynomial.eval (Rat.castHom ℝ) (Sum.elim (candidateKeptValues θ t) y)
  (∀ i, f (S.equations i) = 0) ∧ (∀ i, f (S.denominators i) ≠ 0)

/-- The multipliers exhibit the eliminant identity in the full coordinate ring. -/
structure CandidateIdentityCert {n m : ℕ} (S : CandidateSystem n m) where
  eliminant : CandidatePolynomial (CandidateKept n)
  multipliers : Fin S.equationCount → CandidatePolynomial (CandidateVariable n m)

/-- Specialize the exact parameters while keeping the abscissa polynomial variable. -/
noncomputable def CandidateIdentityCert.eliminantAt {n m : ℕ} {S : CandidateSystem n m}
    (cert : CandidateIdentityCert S) (θ : Fin n → ℝ) : Polynomial ℝ :=
  CandidatePolynomial.eval (Polynomial.C.comp (Rat.castHom ℝ))
    (fun i : CandidateKept n ↦ i.elim Polynomial.X (fun j ↦ Polynomial.C (θ j))) cert.eliminant

private theorem eval_eliminantAt {n m : ℕ} {S : CandidateSystem n m}
    (cert : CandidateIdentityCert S) (θ : Fin n → ℝ) (t : ℝ) :
    (cert.eliminantAt θ).eval t =
      CandidatePolynomial.eval (Rat.castHom ℝ) (candidateKeptValues θ t) cert.eliminant := by
  change Polynomial.evalRingHom t (cert.eliminantAt θ) = _
  rw [CandidateIdentityCert.eliminantAt, CandidatePolynomial.map_eval]
  have hcoeff : (Polynomial.evalRingHom t).comp (Polynomial.C.comp (Rat.castHom ℝ)) =
      Rat.castHom ℝ := by
    apply RingHom.ext
    intro q
    exact Polynomial.eval_C
  have hvalues : (fun i : CandidateKept n ↦ Polynomial.evalRingHom t
      (i.elim Polynomial.X (fun j ↦ Polynomial.C (θ j)))) = candidateKeptValues θ t := by
    funext i
    cases i <;> simp [candidateKeptValues]
  rw [hcoeff, hvalues]

def CandidateIdentityCert.left {n m : ℕ} {S : CandidateSystem n m}
    (cert : CandidateIdentityCert S) : CandidatePolynomial (CandidateVariable n m) :=
  CandidatePolynomial.mul (CandidatePolynomial.product (List.ofFn S.denominators))
    (CandidatePolynomial.extend cert.eliminant)

def CandidateIdentityCert.right {n m : ℕ} {S : CandidateSystem n m}
    (cert : CandidateIdentityCert S) : CandidatePolynomial (CandidateVariable n m) :=
  CandidatePolynomial.sum (List.ofFn fun i ↦ CandidatePolynomial.mul (cert.multipliers i) (S.equations i))

/-- Check the cleared identity by executable rational sparse normalization. -/
def candidateCheck {n m : ℕ} (S : CandidateSystem n m)
    (cert : CandidateIdentityCert S) : Bool :=
  (CandidatePolynomial.normalize (cert.left ++ CandidatePolynomial.neg cert.right)).isEmpty

/-- An accepted identity gives a genuine candidate root at the exact parameters. -/
theorem candidateCheck_sound {n m : ℕ} {S : CandidateSystem n m}
    {cert : CandidateIdentityCert S} (checked : candidateCheck S cert = true)
    {θ : Fin n → ℝ} {t : ℝ} {y : Fin m → ℝ} (hS : S.Holds θ t y) :
    (cert.eliminantAt θ).eval t = 0 := by
  let value := Sum.elim (candidateKeptValues θ t) y
  let f := CandidatePolynomial.eval (Rat.castHom ℝ) value
  have he := CandidatePolynomial.eval_eq_of_normalize_difference
    (Rat.castHom ℝ) value cert.left cert.right (List.isEmpty_iff.mp checked)
  change f cert.left = f cert.right at he
  change (∀ i, f (S.equations i) = 0) ∧ (∀ i, f (S.denominators i) ≠ 0) at hS
  have hleft : f cert.left =
      (∏ i, f (S.denominators i)) *
        CandidatePolynomial.eval (Rat.castHom ℝ) (candidateKeptValues θ t) cert.eliminant := by
    simp [f, value, CandidateIdentityCert.left, CandidatePolynomial.eval_mul,
      CandidatePolynomial.eval_product, CandidatePolynomial.eval_extend, List.prod_ofFn]
  have hright : f cert.right = 0 := by
    have hfold : f cert.right = ∑ i, f (cert.multipliers i) * f (S.equations i) := by
      simp [f, CandidateIdentityCert.right, CandidatePolynomial.eval_sum,
        CandidatePolynomial.eval_mul, List.sum_ofFn]
    rw [hfold]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hS.1 i, mul_zero]
  rw [hleft, hright] at he
  rw [eval_eliminantAt]
  exact (mul_eq_zero.mp he).resolve_left (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hS.2 i)

end CatalanCore.Uniform.Decay.CurveSign
