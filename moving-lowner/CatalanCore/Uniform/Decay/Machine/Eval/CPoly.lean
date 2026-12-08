module

public import CatalanCore.Uniform.Decay.Class.CurveSignClosedFormData
public import CatalanCore.Uniform.Decay.Class.CurveSignRealCandidate

@[expose] public section

/-!# ev-route 4a: complex pairs of real polynomials

A complex-valued polynomial of real variables is a pair (real part, imaginary part) of sparse polynomials.
This is the expansion used by `quadraticModel` (a(z) y^2 + b(z) y + c(z) in the coordinates
(Re z, Im z, Re y, Im y)), with the evaluation lemmas that make its soundness one equivalence.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial)

structure CPair (σ : Type) where
  re : CandidatePolynomial σ
  im : CandidatePolynomial σ

namespace CPair

variable {σ : Type}

/-- The constant `-1`. -/
def negOne : CandidatePolynomial σ := [⟨-1, fun _ => 0⟩]


def add (p q : CPair σ) : CPair σ :=
  ⟨CandidatePolynomial.sum [p.re, q.re], CandidatePolynomial.sum [p.im, q.im]⟩


def mul (p q : CPair σ) : CPair σ :=
  ⟨CandidatePolynomial.sum [CandidatePolynomial.mul p.re q.re,
      CandidatePolynomial.mul negOne (CandidatePolynomial.mul p.im q.im)],
    CandidatePolynomial.sum [CandidatePolynomial.mul p.re q.im, CandidatePolynomial.mul p.im q.re]⟩

def one : CPair σ := ⟨CandidatePolynomial.one σ, []⟩

def I : CPair σ := ⟨[], CandidatePolynomial.one σ⟩

def ofReal (p : CandidatePolynomial σ) : CPair σ := ⟨p, []⟩


def pow (p : CPair σ) : ℕ → CPair σ
  | 0 => one
  | k + 1 => mul (pow p k) p

variable [Fintype σ]

/-- The complex value at real variables `v`. -/
noncomputable def val (v : σ → ℝ) (p : CPair σ) : ℂ :=
  ⟨CandidatePolynomial.eval (Rat.castHom ℝ) v p.re, CandidatePolynomial.eval (Rat.castHom ℝ) v p.im⟩

theorem eval_negOne_mul (v : σ → ℝ) (p : CandidatePolynomial σ) :
    CandidatePolynomial.eval (Rat.castHom ℝ) v (CandidatePolynomial.mul negOne p) =
      -CandidatePolynomial.eval (Rat.castHom ℝ) v p := by
  rw [CandidatePolynomial.eval_mul]
  simp [negOne, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]

theorem eval_one (v : σ → ℝ) :
    CandidatePolynomial.eval (Rat.castHom ℝ) v (CandidatePolynomial.one σ) = 1 := by
  simp [CandidatePolynomial.one, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]

theorem eval_negOne (v : σ → ℝ) :
    CandidatePolynomial.eval (Rat.castHom ℝ) v (negOne : CandidatePolynomial σ) = -1 := by
  simp [negOne, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]

theorem eval_nil (v : σ → ℝ) :
    CandidatePolynomial.eval (Rat.castHom ℝ) v ([] : CandidatePolynomial σ) = 0 := by
  simp [CandidatePolynomial.eval]

theorem val_add (v : σ → ℝ) (p q : CPair σ) : (add p q).val v = p.val v + q.val v := by
  apply Complex.ext <;>
    simp [add, val, CandidatePolynomial.eval_sum]

theorem val_mul (v : σ → ℝ) (p q : CPair σ) : (mul p q).val v = p.val v * q.val v := by
  apply Complex.ext <;>
    simp [mul, val, CandidatePolynomial.eval_sum, CandidatePolynomial.eval_mul, eval_negOne] <;> ring

theorem val_one (v : σ → ℝ) : (one : CPair σ).val v = 1 := by
  apply Complex.ext <;> simp [one, val, eval_one, eval_nil]

theorem val_I (v : σ → ℝ) : (I : CPair σ).val v = Complex.I := by
  apply Complex.ext <;> simp [I, val, eval_one, eval_nil]

theorem val_ofReal (v : σ → ℝ) (p : CandidatePolynomial σ) :
    (ofReal p).val v = ((CandidatePolynomial.eval (Rat.castHom ℝ) v p : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [ofReal, val, CandidatePolynomial.eval]

theorem val_pow (v : σ → ℝ) (p : CPair σ) (k : ℕ) : (p.pow k).val v = (p.val v) ^ k := by
  induction k with
  | zero => simpa [pow] using val_one v
  | succ k ih => rw [pow, val_mul, ih, pow_succ]

end CPair

/-! ## Polynomials in the base variable `z` as pairs in the coordinates (Re z, Im z, parameters) -/

open CPair in
/-- Coordinates `Fin n ⊕ Fin 4`: parameters, then (Re z, Im z, Re y, Im y). -/
def zPair (n : ℕ) : CPair (Fin n ⊕ Fin 4) :=
  ⟨[⟨1, fun s => if s = Sum.inr 0 then 1 else 0⟩], [⟨1, fun s => if s = Sum.inr 1 then 1 else 0⟩]⟩


def monZ {n : ℕ} (t : CandidateMonomial (CandidateKept n)) : CPair (Fin n ⊕ Fin 4) :=
  CPair.mul (CPair.ofReal [⟨t.coeff, Sum.elim (fun j => t.powers (some j)) (fun _ => 0)⟩])
    ((zPair n).pow (t.powers none))


def polyZ {n : ℕ} : SturmPolynomialExpr n → CPair (Fin n ⊕ Fin 4)
  | [] => ⟨[], []⟩
  | t :: rest => CPair.add (monZ t) (polyZ rest)


def cpolyZ {n : ℕ} (p : ClosedFormComplexPolynomial n) : CPair (Fin n ⊕ Fin 4) :=
  CPair.add (polyZ p.realCoefficients) (CPair.mul CPair.I (polyZ p.imagCoefficients))

/-- The point `z` of the coordinates `v`. -/
def zOf {n : ℕ} (v : Fin n ⊕ Fin 4 → ℝ) : ℂ := ⟨v (Sum.inr 0), v (Sum.inr 1)⟩

theorem val_zPair {n : ℕ} (v : Fin n ⊕ Fin 4 → ℝ) : (zPair n).val v = zOf v := by
  apply Complex.ext <;>
    simp [zPair, CPair.val, zOf, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial,
      Fintype.prod_sum_type]

theorem val_monZ {n : ℕ} (v : Fin n ⊕ Fin 4 → ℝ) (t : CandidateMonomial (CandidateKept n)) :
    (monZ t).val v = CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
      (fun i => i.elim (zOf v) (fun j => (v (Sum.inl j) : ℂ))) t := by
  rw [monZ, CPair.val_mul, CPair.val_ofReal, CPair.val_pow, val_zPair]
  simp [CandidatePolynomial.eval, CandidatePolynomial.evalMonomial, Fintype.prod_sum_type,
    Fintype.prod_option, mul_assoc]
  exact Or.inl (mul_comm _ _)

theorem val_polyZ {n : ℕ} (v : Fin n ⊕ Fin 4 → ℝ) (p : SturmPolynomialExpr n) :
    (polyZ p).val v = CandidatePolynomial.eval (Rat.castHom ℂ)
      (fun i => i.elim (zOf v) (fun j => (v (Sum.inl j) : ℂ))) p := by
  induction p with
  | nil => apply Complex.ext <;> simp [polyZ, CPair.val, CandidatePolynomial.eval]
  | cons t rest ih =>
    rw [polyZ, CPair.val_add, val_monZ, ih]
    simp [CandidatePolynomial.eval]

theorem val_cpolyZ {n : ℕ} (v : Fin n ⊕ Fin 4 → ℝ) (p : ClosedFormComplexPolynomial n) :
    (cpolyZ p).val v =
      CandidatePolynomial.eval (Rat.castHom ℂ)
        (fun i => i.elim (zOf v) (fun j => (v (Sum.inl j) : ℂ))) p.realCoefficients +
      Complex.I * CandidatePolynomial.eval (Rat.castHom ℂ)
        (fun i => i.elim (zOf v) (fun j => (v (Sum.inl j) : ℂ))) p.imagCoefficients := by
  rw [cpolyZ, CPair.val_add, CPair.val_mul, CPair.val_I, val_polyZ, val_polyZ]

/-- `y` as the pair of coordinates 2 and 3. -/
def yPair (n : ℕ) : CPair (Fin n ⊕ Fin 4) :=
  ⟨[⟨1, fun s => if s = Sum.inr 2 then 1 else 0⟩], [⟨1, fun s => if s = Sum.inr 3 then 1 else 0⟩]⟩

theorem val_yPair {n : ℕ} (v : Fin n ⊕ Fin 4 → ℝ) :
    (yPair n).val v = ⟨v (Sum.inr 2), v (Sum.inr 3)⟩ := by
  apply Complex.ext <;>
    simp [yPair, CPair.val, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial,
      Fintype.prod_sum_type]

/-- A complex polynomial of the base variable at the point `z`, parameters `x` (the value that
`complexPolyEval` of `Period.lean` also computes). -/
noncomputable def cpolyAt {n : ℕ} (p : ClosedFormComplexPolynomial n) (x : Fin n → ℝ) (z : ℂ) : ℂ :=
  CandidatePolynomial.eval (Rat.castHom ℂ) (fun i => i.elim z (fun j => (x j : ℂ))) p.realCoefficients +
    Complex.I * CandidatePolynomial.eval (Rat.castHom ℂ) (fun i => i.elim z (fun j => (x j : ℂ)))
      p.imagCoefficients

theorem val_cpolyZ_at {n : ℕ} (x : Fin n → ℝ) (y : Fin 4 → ℝ) (p : ClosedFormComplexPolynomial n) :
    (cpolyZ p).val (Sum.elim x y) = cpolyAt p x ⟨y 0, y 1⟩ := by
  rw [val_cpolyZ]
  rfl

end CatalanCore.Uniform.Decay.Machine
