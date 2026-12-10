module

public import CatalanCore.Uniform.Decay.Machine.Curve

@[expose] public section

/-!# ev-reduce: the exact algebraic identities of a reduction, checked by clearing denominators

Two kinds of identity occur, both polynomial identities over `ℚ` after the usual real/imaginary split.

1. Model identities (`F''` against the reduced differential): equal as rational functions of the model
   coordinates only modulo the model's equations. The generator supplies one cofactor per equation;
   `modelIdentityCheck` verifies `X ≡ Y + Σ cofactor_i · equation_i` by `normalize`. Sound for every real
   point of the model.
2. Identities in the uniformizer `u` and the parameters (the Hermite splitting `R = Σ c_j b_j + S'Q + SQ'/2`,
   the partial fractions): `uIdentityCheck`, with `i` as a variable and the cofactor of `i² + 1`, so the
   coefficients stay in `ℚ(i)` through plain `ℚ`-polynomials.

Everything is a Boolean on syntax with a proved soundness lemma. No kinds, roots or families occur.
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine

/-! ## 1. Identities modulo the model -/

/-- The real value of a coordinate polynomial at the parameters `x` and the model coordinates `y`. -/
noncomputable def cpEval {n arity : ℕ} (p : CoordinatePolynomial n arity) (x : Fin n → ℝ)
    (y : Fin arity → ℝ) : ℝ :=
  CandidatePolynomial.eval (Rat.castHom ℝ) (Sum.elim x y) p

/-- The complex value of a complex coordinate polynomial. -/
noncomputable def ccEval {n arity : ℕ} (p : CoordinateComplexPolynomial n arity) (x : Fin n → ℝ)
    (y : Fin arity → ℝ) : ℂ :=
  ⟨cpEval p.realPart x y, cpEval p.imaginaryPart x y⟩

/-- `Σ cofactor_i · equation_i`. -/
def modelIdealSum {n arity : ℕ} (m : CurveModel n arity) (cof : List (CoordinatePolynomial n arity)) :
    CoordinatePolynomial n arity :=
  CandidatePolynomial.sum (List.zipWith CandidatePolynomial.mul cof m.equations)

theorem eval_zipWith_mul_eq_zero {σ : Type} [Fintype σ] (value : σ → ℝ) :
    ∀ (cs es : List (CandidatePolynomial σ)),
      (∀ e ∈ es, CandidatePolynomial.eval (Rat.castHom ℝ) value e = 0) →
      CandidatePolynomial.eval (Rat.castHom ℝ) value
        (CandidatePolynomial.sum (List.zipWith CandidatePolynomial.mul cs es)) = 0
  | [], _, _ => by simp [CandidatePolynomial.sum, CandidatePolynomial.eval]
  | _ :: _, [], _ => by simp [CandidatePolynomial.sum, CandidatePolynomial.eval]
  | c :: cs, e :: es, h => by
    have hrest := eval_zipWith_mul_eq_zero value cs es fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have he := h e (List.mem_cons_self ..)
    have hz : List.zipWith CandidatePolynomial.mul (c :: cs) (e :: es) =
        CandidatePolynomial.mul c e :: List.zipWith CandidatePolynomial.mul cs es := rfl
    rw [hz]
    have hs : CandidatePolynomial.sum (CandidatePolynomial.mul c e :: List.zipWith
        CandidatePolynomial.mul cs es) = CandidatePolynomial.mul c e ++
        CandidatePolynomial.sum (List.zipWith CandidatePolynomial.mul cs es) := rfl
    rw [hs]
    have hap : ∀ p q : CandidatePolynomial σ,
        CandidatePolynomial.eval (Rat.castHom ℝ) value (p ++ q) =
          CandidatePolynomial.eval (Rat.castHom ℝ) value p +
            CandidatePolynomial.eval (Rat.castHom ℝ) value q := by
      intro p q
      simp [CandidatePolynomial.eval]
    rw [hap, CandidatePolynomial.eval_mul, he, mul_zero, hrest, add_zero]

/-- `X ≡ Y` modulo the model's equations, with the generator's cofactors. -/
def modelIdentityCheck {n arity : ℕ} (m : CurveModel n arity) (cof : List (CoordinatePolynomial n arity))
    (X Y : CoordinatePolynomial n arity) : Bool :=
  (CandidatePolynomial.normalize
    (X ++ CandidatePolynomial.neg (CandidatePolynomial.sum [Y, modelIdealSum m cof]))).isEmpty

theorem modelIdentityCheck_sound {n arity : ℕ} (m : CurveModel n arity)
    (cof : List (CoordinatePolynomial n arity)) (X Y : CoordinatePolynomial n arity)
    (h : modelIdentityCheck m cof X Y = true) {x : Fin n → ℝ} {y : Fin arity → ℝ}
    (hm : m.Holds x y) : cpEval X x y = cpEval Y x y := by
  have hn : CandidatePolynomial.normalize
      (X ++ CandidatePolynomial.neg (CandidatePolynomial.sum [Y, modelIdealSum m cof])) = [] :=
    List.isEmpty_iff.mp h
  have h1 := CandidatePolynomial.eval_eq_of_normalize_difference (Rat.castHom ℝ) (Sum.elim x y) X
    (CandidatePolynomial.sum [Y, modelIdealSum m cof]) hn
  rw [CandidatePolynomial.eval_sum] at h1
  have h0 := eval_zipWith_mul_eq_zero (Sum.elim x y) cof m.equations hm
  unfold cpEval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  unfold modelIdealSum at h1
  rw [h0, add_zero] at h1
  exact h1

/-- The complex cross-multiplied identity `A D = C B`, real part then imaginary part, each modulo the
model. The two cofactor lists are the generator's. -/
def ccCrossCheck {n arity : ℕ} (m : CurveModel n arity)
    (cofRe cofIm : List (CoordinatePolynomial n arity))
    (A B C D : CoordinateComplexPolynomial n arity) : Bool :=
  modelIdentityCheck m cofRe
    (CandidatePolynomial.sum [CandidatePolynomial.mul A.realPart D.realPart,
      CandidatePolynomial.mul C.imaginaryPart B.imaginaryPart])
    (CandidatePolynomial.sum [CandidatePolynomial.mul C.realPart B.realPart,
      CandidatePolynomial.mul A.imaginaryPart D.imaginaryPart]) &&
  modelIdentityCheck m cofIm
    (CandidatePolynomial.sum [CandidatePolynomial.mul A.realPart D.imaginaryPart,
      CandidatePolynomial.mul A.imaginaryPart D.realPart])
    (CandidatePolynomial.sum [CandidatePolynomial.mul C.realPart B.imaginaryPart,
      CandidatePolynomial.mul C.imaginaryPart B.realPart])

theorem ccCrossCheck_sound {n arity : ℕ} (m : CurveModel n arity)
    (cofRe cofIm : List (CoordinatePolynomial n arity))
    (A B C D : CoordinateComplexPolynomial n arity)
    (h : ccCrossCheck m cofRe cofIm A B C D = true) {x : Fin n → ℝ} {y : Fin arity → ℝ}
    (hm : m.Holds x y) : ccEval A x y * ccEval D x y = ccEval C x y * ccEval B x y := by
  unfold ccCrossCheck at h
  rw [Bool.and_eq_true] at h
  have h1 := modelIdentityCheck_sound m cofRe _ _ h.1 hm
  have h2 := modelIdentityCheck_sound m cofIm _ _ h.2 hm
  simp only [cpEval, CandidatePolynomial.eval_sum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, CandidatePolynomial.eval_mul] at h1 h2
  apply Complex.ext
  · simp only [ccEval, cpEval, Complex.mul_re]
    linarith
  · simp only [ccEval, cpEval, Complex.mul_im]
    linarith

/-- The rational function `A / B` of the model coordinates: the complex division of the two values. -/
noncomputable def ratValue {n arity : ℕ} (r : CoordinateRationalFunction n arity) (x : Fin n → ℝ)
    (y : Fin arity → ℝ) : ℂ :=
  ccEval r.numerator x y / ccEval r.denominator x y

/-- `r₁ = r₂` on the model, from the cross-multiplied identity, where both denominators are nonzero
(the route check certifies this along a leg). -/
theorem ratValue_eq_of_cross {n arity : ℕ} (m : CurveModel n arity)
    (cofRe cofIm : List (CoordinatePolynomial n arity)) (r₁ r₂ : CoordinateRationalFunction n arity)
    (h : ccCrossCheck m cofRe cofIm r₁.numerator r₁.denominator r₂.numerator r₂.denominator = true)
    {x : Fin n → ℝ} {y : Fin arity → ℝ} (hm : m.Holds x y)
    (hb : ccEval r₁.denominator x y ≠ 0) (hd : ccEval r₂.denominator x y ≠ 0) :
    ratValue r₁ x y = ratValue r₂ x y := by
  have := ccCrossCheck_sound m cofRe cofIm _ _ _ _ h hm
  unfold ratValue
  rw [div_eq_div_iff hb hd]
  exact this

/-! ## 2. Identities in the uniformizer and the parameters -/

/-- The polynomial `i² + 1` in the variables `(x, u, i)`: `i` is the variable `inr 1`. -/
def iRelation (n : ℕ) : CandidatePolynomial (Fin n ⊕ Fin 2) :=
  [⟨1, fun v => if v = Sum.inr 1 then 2 else 0⟩, ⟨1, fun _ => 0⟩]

/-- The valuation `(x, u, i) ↦ (x, u, √-1)`. -/
noncomputable def uValuation {n : ℕ} (x : Fin n → ℝ) (u : ℂ) : Fin n ⊕ Fin 2 → ℂ :=
  Sum.elim (fun j => (x j : ℂ)) ![u, Complex.I]

theorem eval_iRelation {n : ℕ} (x : Fin n → ℝ) (u : ℂ) :
    CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) (iRelation n) = 0 := by
  simp [iRelation, CandidatePolynomial.eval, CandidatePolynomial.evalMonomial, uValuation,
    Fintype.prod_sum_type]

/-- `p ≡ q` as polynomials in `(x, u, i)` modulo `i² + 1`, with a cofactor of `i² + 1`. -/
def uIdentityCheck {n : ℕ} (cof p q : CandidatePolynomial (Fin n ⊕ Fin 2)) : Bool :=
  (CandidatePolynomial.normalize
    (p ++ CandidatePolynomial.neg
      (CandidatePolynomial.sum [q, CandidatePolynomial.mul cof (iRelation n)]))).isEmpty

theorem uIdentityCheck_sound {n : ℕ} (cof p q : CandidatePolynomial (Fin n ⊕ Fin 2))
    (h : uIdentityCheck cof p q = true) (x : Fin n → ℝ) (u : ℂ) :
    CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) p =
      CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) q := by
  have hn : CandidatePolynomial.normalize (p ++ CandidatePolynomial.neg
      (CandidatePolynomial.sum [q, CandidatePolynomial.mul cof (iRelation n)])) = [] :=
    List.isEmpty_iff.mp h
  have h1 := CandidatePolynomial.eval_eq_of_normalize_difference (Rat.castHom ℂ) (uValuation x u) p
    (CandidatePolynomial.sum [q, CandidatePolynomial.mul cof (iRelation n)]) hn
  rw [CandidatePolynomial.eval_sum] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    CandidatePolynomial.eval_mul, eval_iRelation, mul_zero] at h1
  exact h1

#print axioms modelIdentityCheck_sound
#print axioms ccCrossCheck_sound
#print axioms ratValue_eq_of_cross
#print axioms uIdentityCheck_sound

end CatalanCore.Uniform.Decay.Machine.Eval
