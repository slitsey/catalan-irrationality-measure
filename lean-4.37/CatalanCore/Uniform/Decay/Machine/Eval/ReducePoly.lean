module

public import CatalanCore.Uniform.Decay.Machine.Eval.ReduceCert
public import CatalanCore.Uniform.Decay.Machine.Eval.ReduceEll

@[expose] public section

/-!# ev-reduce round 2: the bridge from certificate syntax to functions

The formal derivative of a `CandidatePolynomial` in one variable, with `HasDerivAt` of its evaluation, the
quotient rule for a rational `N / D`, and `hermite_leg_sound` fed from checked polynomial data
(`Q`, `S`, the canonical terms and `R` as polynomials in `(x, u, i)`).
-/
namespace CatalanCore.Uniform.Decay.Machine.Eval

open CatalanCore.Uniform.Decay.CurveSign
open MeasureTheory Set Filter Topology

section formal

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The derivative of a monomial in the variable `j`. -/
def dMonomial (j : σ) (t : CandidateMonomial σ) : CandidateMonomial σ :=
  ⟨t.coeff * (t.powers j : ℚ), Function.update t.powers j (t.powers j - 1)⟩

def dPoly (j : σ) (p : CandidatePolynomial σ) : CandidatePolynomial σ := p.map (dMonomial j)

theorem evalMonomial_update (j : σ) (value : σ → ℂ) (w : ℂ) (t : CandidateMonomial σ) :
    CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (Function.update value j w) t =
      (t.coeff : ℂ) * (w ^ t.powers j * ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i) := by
  unfold CandidatePolynomial.evalMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 2
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem evalMonomial_dMonomial (j : σ) (value : σ → ℂ) (w : ℂ) (t : CandidateMonomial σ) :
    CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (Function.update value j w) (dMonomial j t) =
      (t.coeff : ℂ) * ((t.powers j : ℂ) * (w ^ (t.powers j - 1) *
        ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i)) := by
  rw [evalMonomial_update]
  simp only [dMonomial, Function.update_self]
  have : ∏ i ∈ Finset.univ.erase j, value i ^ (Function.update t.powers j (t.powers j - 1)) i =
      ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this]
  push_cast
  ring

theorem hasDerivAt_evalMonomial (j : σ) (value : σ → ℂ) (u : ℂ) (t : CandidateMonomial σ) :
    HasDerivAt (fun w => CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (Function.update value j w) t)
      (CandidatePolynomial.evalMonomial (Rat.castHom ℂ) (Function.update value j u) (dMonomial j t)) u := by
  have hfun : (fun w => CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
      (Function.update value j w) t) = fun w => (t.coeff : ℂ) *
        (w ^ t.powers j * ∏ i ∈ Finset.univ.erase j, value i ^ t.powers i) :=
    funext fun w => evalMonomial_update j value w t
  rw [hfun, evalMonomial_dMonomial]
  have h := (((hasDerivAt_pow (t.powers j) u).mul_const
    (∏ i ∈ Finset.univ.erase j, value i ^ t.powers i)).const_mul (t.coeff : ℂ))
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_evalPoly (j : σ) (value : σ → ℂ) (u : ℂ) (p : CandidatePolynomial σ) :
    HasDerivAt (fun w => CandidatePolynomial.eval (Rat.castHom ℂ) (Function.update value j w) p)
      (CandidatePolynomial.eval (Rat.castHom ℂ) (Function.update value j u) (dPoly j p)) u := by
  induction p with
  | nil => simpa [CandidatePolynomial.eval, dPoly] using hasDerivAt_const u (0 : ℂ)
  | cons t p ih =>
    exact (hasDerivAt_evalMonomial j value u t).add ih

end formal

/-! ## The uniformizer variable -/

theorem uValuation_eq_update {n : ℕ} (x : Fin n → ℝ) (u w : ℂ) :
    uValuation x w = Function.update (uValuation x u) (Sum.inr 0) w := by
  funext i
  rcases i with j | k
  · simp [uValuation, Function.update_of_ne]
  · fin_cases k
    · simp [uValuation]
    · simp [uValuation, Function.update_of_ne]

/-- The polynomial `p(x, u, i)` as a function of `u` has the formal derivative as its derivative. -/
theorem hasDerivAt_uPoly {n : ℕ} (x : Fin n → ℝ) (p : CandidatePolynomial (Fin n ⊕ Fin 2)) (u : ℂ) :
    HasDerivAt (fun w => CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x w) p)
      (CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) (dPoly (Sum.inr 0) p)) u := by
  have h := hasDerivAt_evalPoly (Sum.inr (0 : Fin 2)) (uValuation x u) u p
  have e : ∀ w, uValuation x w = Function.update (uValuation x u) (Sum.inr 0) w :=
    fun w => uValuation_eq_update x u w
  simp only [← e] at h
  exact h

/-- The quotient rule for a rational function `N / D` of the uniformizer, `D(u) ≠ 0`. -/
theorem hasDerivAt_uRat {n : ℕ} (x : Fin n → ℝ) (N D : CandidatePolynomial (Fin n ⊕ Fin 2)) (u : ℂ)
    (hD : CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) D ≠ 0) :
    HasDerivAt (fun w => CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x w) N /
        CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x w) D)
      ((CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) (dPoly (Sum.inr 0) N) *
          CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) D -
        CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) N *
          CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) (dPoly (Sum.inr 0) D)) /
        CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x u) D ^ 2) u :=
  (hasDerivAt_uPoly x N u).div (hasDerivAt_uPoly x D u) hD

/-- The value at `(x, w)` of a polynomial in `(x, u, i)`. -/
noncomputable def evalU {n : ℕ} (x : Fin n → ℝ) (p : CandidatePolynomial (Fin n ⊕ Fin 2)) (w : ℂ) : ℂ :=
  CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x w) p

/-- The checked Hermite splitting `R = Σ b_j + S' Q + S Q'/2` (the `c_j` are folded into the `b_j`). -/
def hermiteCheck {n m : ℕ} (cof Rp Qp Sp : CandidatePolynomial (Fin n ⊕ Fin 2))
    (bp : Fin m → CandidatePolynomial (Fin n ⊕ Fin 2)) : Bool :=
  uIdentityCheck cof Rp (CandidatePolynomial.sum (List.ofFn bp ++
    [CandidatePolynomial.mul (dPoly (Sum.inr 0) Sp) Qp,
     CandidatePolynomial.mul [⟨1 / 2, fun _ => 0⟩]
       (CandidatePolynomial.mul Sp (dPoly (Sum.inr 0) Qp))]))

theorem hermiteCheck_sound {n m : ℕ} (cof Rp Qp Sp : CandidatePolynomial (Fin n ⊕ Fin 2))
    (bp : Fin m → CandidatePolynomial (Fin n ⊕ Fin 2)) (h : hermiteCheck cof Rp Qp Sp bp = true)
    (x : Fin n → ℝ) (w : ℂ) :
    evalU x Rp w = ∑ j, 1 * evalU x (bp j) w + evalU x (dPoly (Sum.inr 0) Sp) w * evalU x Qp w +
      evalU x Sp w * evalU x (dPoly (Sum.inr 0) Qp) w / 2 := by
  have h1 := uIdentityCheck_sound _ _ _ h x w
  unfold evalU
  rw [h1, CandidatePolynomial.eval_sum]
  simp only [List.map_append, List.map_ofFn, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, List.sum_ofFn, CandidatePolynomial.eval_mul,
    Function.comp_def, one_mul]
  have hc : CandidatePolynomial.eval (Rat.castHom ℂ) (uValuation x w)
      ([⟨1 / 2, fun _ => 0⟩] : CandidatePolynomial (Fin n ⊕ Fin 2)) = 1 / 2 := by
    simp [CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]
  rw [hc]
  ring

/-- SOUNDNESS from certificate syntax: `hermite_leg_sound` with `Q, S, R, b_j` the evaluations of checked
polynomials, their derivatives the formal derivatives. `DifferentiableAt` of `Y` is an argument (the route
check supplies it, ev-route step 4b). -/
theorem hermite_leg_sound_cert {n m : ℕ} (x : Fin n → ℝ) {a b : ℝ} (hab : a < b)
    (cof Rp Qp Sp : CandidatePolynomial (Fin n ⊕ Fin 2))
    (bp : Fin m → CandidatePolynomial (Fin n ⊕ Fin 2)) (hcert : hermiteCheck cof Rp Qp Sp bp = true)
    (u Y u' g : ℝ → ℂ) {ya yb : ℂ}
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hY : ∀ t ∈ Ioo a b, DifferentiableAt ℝ Y t)
    (hYQ : ∀ t ∈ Ioo a b, Y t ^ 2 = evalU x Qp (u t)) (hY0 : ∀ t ∈ Ioo a b, Y t ≠ 0)
    (hg : ∀ t ∈ Ioo a b, g t = evalU x Rp (u t) * u' t / Y t)
    (hgi : IntervalIntegrable g volume a b)
    (hφ : ∀ j, IntervalIntegrable (fun t => evalU x (bp j) (u t) * u' t / Y t) volume a b)
    (ha : Tendsto (fun t => evalU x Sp (u t) * Y t) (𝓝[>] a) (𝓝 ya))
    (hb : Tendsto (fun t => evalU x Sp (u t) * Y t) (𝓝[<] b) (𝓝 yb)) :
    ∫ t in a..b, g t = (∑ j, ∫ t in a..b, evalU x (bp j) (u t) * u' t / Y t) + (yb - ya) := by
  have h := hermite_leg_sound hab (m := m) (fun _ => (1 : ℂ)) (fun j w => evalU x (bp j) w)
    (evalU x Qp) (evalU x (dPoly (Sum.inr 0) Qp)) (evalU x Sp) (evalU x (dPoly (Sum.inr 0) Sp))
    (evalU x Rp) u Y u' g (ya := ya) (yb := yb) hu hY hYQ hY0
    (fun t _ => hasDerivAt_uPoly x Qp (u t)) (fun t _ => hasDerivAt_uPoly x Sp (u t)) hg
    (fun t _ => hermiteCheck_sound cof Rp Qp Sp bp hcert x (u t)) hgi hφ ha hb
  simpa using h

#print axioms hasDerivAt_uPoly
#print axioms hasDerivAt_uRat

#print axioms hermiteCheck_sound
#print axioms hermite_leg_sound_cert

end CatalanCore.Uniform.Decay.Machine.Eval
