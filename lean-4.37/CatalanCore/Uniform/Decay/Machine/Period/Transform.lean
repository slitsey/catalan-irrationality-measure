module

public import CatalanCore.Uniform.Decay.Machine.Eval.CPolyAlg
public import CatalanCore.Uniform.Decay.Machine.Period.LiftAux
public import CatalanCore.Uniform.Decay.Machine.Period.Surface

@[expose] public section

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!# DF05 proof wave, group A: the chart transforms (T3b)

`CurvePoly.inf_eval_proved` and `CurvePoly.blowUp_eval_proved`: the chart transform at infinity and the
blow-up evaluate as stated. They live outside `Curve.lean` because their proofs use the algebra of
`cpolyAt` (`Eval/CPolyAlg`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial ClosedFormComplexExpr)
open Filter Topology

section
variable {n : ℕ}

theorem foldl_max_ge (L : List ℤ) :
    ∀ (a : ℤ), a ≤ L.foldl max a ∧ ∀ x ∈ L, x ≤ L.foldl max a := by
  induction L with
  | nil => intro a; simp
  | cons b L ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨le_trans (le_max_left a b) h1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans (le_max_right a x) h1
    · exact h2 x hx

/-- The monomial of the chart transform at infinity. -/
def infMono (d κk : ℤ) (t : CandidateMonomial (CandidateKept n)) : CandidateMonomial (CandidateKept n) :=
  ⟨t.coeff, fun i => if i = none then (d - (t.powers none : ℤ) - κk).toNat else t.powers i⟩

theorem evalMonomial_infMono (u : ℂ) (hu : u ≠ 0) (x : Fin n → ℝ)
    (t : CandidateMonomial (CandidateKept n)) (d κk : ℤ) (hd : (t.powers none : ℤ) + κk ≤ d) :
    CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim u (fun j => (x j : ℂ))) (infMono d κk t) =
    u ^ d * u ^ (-κk) * CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim u⁻¹ (fun j => (x j : ℂ))) t := by
  have hm : ((d - (t.powers none : ℤ) - κk).toNat : ℤ) = d + (-κk) + (-((t.powers none : ℕ) : ℤ)) := by
    rw [Int.toNat_of_nonneg (by omega)]; ring
  have key : u ^ ((d - (t.powers none : ℤ) - κk).toNat) =
      u ^ d * u ^ (-κk) * (u⁻¹) ^ (t.powers none) := by
    rw [show u ^ ((d - (t.powers none : ℤ) - κk).toNat) =
        u ^ (((d - (t.powers none : ℤ) - κk).toNat : ℕ) : ℤ) from (zpow_natCast _ _).symm]
    rw [hm, zpow_add₀ hu, zpow_add₀ hu]
    congr 1
    rw [zpow_neg, zpow_natCast, inv_pow]
  have e1 : ∏ i : Option (Fin n), (i.elim u (fun j => (x j : ℂ))) ^
      (if i = none then (d - (t.powers none : ℤ) - κk).toNat else t.powers i) =
      u ^ ((d - (t.powers none : ℤ) - κk).toNat) * ∏ j : Fin n, (x j : ℂ) ^ (t.powers (some j)) := by
    rw [Fintype.prod_option]; simp
  have e2 : ∏ i : Option (Fin n), (i.elim u⁻¹ (fun j => (x j : ℂ))) ^ (t.powers i) =
      (u⁻¹) ^ (t.powers none) * ∏ j : Fin n, (x j : ℂ) ^ (t.powers (some j)) := by
    rw [Fintype.prod_option]; simp
  unfold CandidatePolynomial.evalMonomial infMono
  dsimp only
  rw [e1, e2, key]
  ring

theorem eval_map_infMono (u : ℂ) (hu : u ≠ 0) (x : Fin n → ℝ) (d κk : ℤ)
    (L : List (CandidateMonomial (CandidateKept n))) (hL : ∀ t ∈ L, (t.powers none : ℤ) + κk ≤ d) :
    CandidatePolynomial.eval (Rat.castHom ℂ) (fun i : CandidateKept n => i.elim u (fun j => (x j : ℂ)))
      (L.map (infMono d κk)) =
    u ^ d * u ^ (-κk) * CandidatePolynomial.eval (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim u⁻¹ (fun j => (x j : ℂ))) L := by
  induction L with
  | nil => simp [CandidatePolynomial.eval]
  | cons t L ih =>
    have := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons, List.map_map] at this ⊢
    rw [this, show CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim u (fun j => (x j : ℂ))) (infMono d κk t) =
        u ^ d * u ^ (-κk) * CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim u⁻¹ (fun j => (x j : ℂ))) t from
        evalMonomial_infMono u hu x t d κk (hL t (List.mem_cons_self ..))]
    ring

theorem CurvePoly.mono_le_infDegree (P : CurvePoly n) (κ : ℤ) (k : Fin (P.deg + 1))
    (t : CandidateMonomial (CandidateKept n)) (ht : t ∈ CurvePoly.monomials (P.coeff k)) :
    (t.powers none : ℤ) + κ * (k.val : ℤ) ≤ (P.infDegree κ : ℤ) := by
  unfold CurvePoly.infDegree
  set L : List ℤ := ((List.finRange (P.deg + 1)).flatMap fun k =>
      (CurvePoly.monomials (P.coeff k)).map fun t => κ * (k.val : ℤ) + (t.powers none : ℤ)) with hL
  have hmem : κ * (k.val : ℤ) + (t.powers none : ℤ) ∈ L := by
    rw [hL, List.mem_flatMap]
    exact ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
  obtain ⟨h0, h1⟩ := foldl_max_ge L 0
  have := h1 _ hmem
  rw [Int.toNat_of_nonneg h0]
  linarith

theorem cpolyAt_inf_coeff (P : CurvePoly n) (κ : ℤ) (x : Fin n → ℝ) (u : ℂ) (hu : u ≠ 0)
    (k : Fin (P.deg + 1)) :
    cpolyAt ((P.inf κ).coeff k) x u =
      u ^ (P.infDegree κ : ℤ) * u ^ (-(κ * (k.val : ℤ))) * cpolyAt (P.coeff k) x u⁻¹ := by
  have hc : (P.inf κ).coeff k = ⟨(P.coeff k).realCoefficients.map (infMono (P.infDegree κ : ℤ) (κ * k.val)),
      (P.coeff k).imagCoefficients.map (infMono (P.infDegree κ : ℤ) (κ * k.val))⟩ := rfl
  rw [hc]
  unfold cpolyAt
  dsimp only
  rw [eval_map_infMono u hu x _ _ _ (fun t ht => P.mono_le_infDegree κ k t
      (List.mem_append_left _ ht)),
    eval_map_infMono u hu x _ _ _ (fun t ht => P.mono_le_infDegree κ k t
      (List.mem_append_right _ ht))]
  ring

/-- T3b: the chart transform at infinity evaluates as `u^d P(1/u, v u^{-κ})`. -/
theorem CurvePoly.inf_eval_proved (P : CurvePoly n) (κ : ℤ) (x : Fin n → ℝ) {u v : ℂ} (hu : u ≠ 0) :
    (P.inf κ).eval x u v = u ^ (P.infDegree κ) * P.eval x u⁻¹ (v * u ^ (-κ)) := by
  show ∑ k : Fin (P.deg + 1), cpolyAt ((P.inf κ).coeff k) x u * v ^ (k : ℕ) =
    u ^ (P.infDegree κ) * ∑ k : Fin (P.deg + 1), cpolyAt (P.coeff k) x u⁻¹ * (v * u ^ (-κ)) ^ (k : ℕ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cpolyAt_inf_coeff P κ x u hu k]
  have e : (u ^ (-κ)) ^ (k : ℕ) = u ^ (-(κ * (k.val : ℤ))) := by
    rw [show (u ^ (-κ)) ^ (k : ℕ) = u ^ (-κ * ((k : ℕ) : ℤ)) from (zpow_mul u (-κ) k).symm.trans (by simp)]
    congr 1; ring
  rw [mul_pow, e, ← zpow_natCast u (P.infDegree κ)]
  ring


/-! ### The blow-up -/

theorem cpolyAt_zVar (x : Fin n → ℝ) (τ : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.zVar : ClosedFormComplexPolynomial n) x τ = τ := by
  simp [cpolyAt, ClosedFormComplexPolynomial.zVar, CandidatePolynomial.eval,
    CandidatePolynomial.evalMonomial, Fintype.prod_option]

theorem CurvePoly.eval_smul (c : ClosedFormComplexPolynomial n) (P : CurvePoly n) (x : Fin n → ℝ)
    (z y : ℂ) : (CurvePoly.smul c P).eval x z y = cpolyAt c x z * P.eval x z y := by
  show ∑ k : Fin (P.deg + 1), cpolyAt (ClosedFormComplexPolynomial.mul c (P.coeff k)) x z * y ^ (k : ℕ) = _
  unfold CurvePoly.eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cpolyAt_mul]; ring

theorem CurvePoly.eval_pow (P : CurvePoly n) (j : ℕ) (x : Fin n → ℝ) (z y : ℂ) :
    (CurvePoly.pow P j).eval x z y = (P.eval x z y) ^ j := by
  induction j with
  | zero =>
    show ∑ k : Fin (0 + 1), cpolyAt (ClosedFormComplexPolynomial.one : ClosedFormComplexPolynomial n) x z *
      y ^ (k : ℕ) = (P.eval x z y) ^ 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [cpolyAt_one]
  | succ j ih =>
    have := CurvePoly.eval_mul (CurvePoly.pow P j) P x z y
    show (CurvePoly.mul (CurvePoly.pow P j) P).eval x z y = _
    rw [pow_succ, ← ih]; exact this

theorem CurvePoly.eval_foldr (f : ℕ → CurvePoly n) (L : List ℕ) (x : Fin n → ℝ) (z y : ℂ) :
    (L.foldr (fun j acc => CurvePoly.add (f j) acc)
      (⟨0, fun _ => ClosedFormComplexPolynomial.zero⟩ : CurvePoly n)).eval x z y =
      (L.map fun j => (f j).eval x z y).sum := by
  induction L with
  | nil => simp [CurvePoly.eval, cpolyAt_zero]
  | cons j L ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    exact CurvePoly.eval_add (f j) _ x z y

theorem eval_Ypoly (y0 : ClosedFormComplexExpr n) (k : ℕ) (x : Fin n → ℝ) (τ w : ℂ) :
    (⟨1, fun i => if i.val = 0 then ClosedFormComplexPolynomial.ofExpr y0
        else ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar k⟩ : CurvePoly n).eval x τ w =
      cpt x y0 + τ ^ k * w := by
  unfold CurvePoly.eval
  rw [Fin.sum_univ_two]
  simp [cpolyAt_ofExpr, cpolyAt_pow, cpolyAt_zVar]

/-- The cleared composite of the blow-up before the power of `τ` is divided out. -/
def blowUpSum (P : CurvePoly n) (a κ' y0 : ClosedFormComplexExpr n) (e k : ℕ) : CurvePoly n :=
  (List.range (P.deg + 1)).foldr
    (fun j acc => CurvePoly.add (CurvePoly.smul (ClosedFormComplexPolynomial.subst
      (ClosedFormComplexPolynomial.add (ClosedFormComplexPolynomial.ofExpr a)
        (ClosedFormComplexPolynomial.mul (ClosedFormComplexPolynomial.ofExpr κ')
          (ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar e))) (P.coeffAt j))
      (CurvePoly.pow ⟨1, fun i => if i.val = 0 then ClosedFormComplexPolynomial.ofExpr y0
        else ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar k⟩ j)) acc)
    ⟨0, fun _ => ClosedFormComplexPolynomial.zero⟩

theorem CurvePoly.blowUp_eq (P : CurvePoly n) (a κ' y0 : ClosedFormComplexExpr n) (e k : ℕ) :
    P.blowUp a κ' y0 e k = (blowUpSum P a κ' y0 e k).divLow := rfl

theorem eval_blowUpSum (P : CurvePoly n) (a κ' y0 : ClosedFormComplexExpr n) (e k : ℕ)
    (x : Fin n → ℝ) (τ w : ℂ) :
    (blowUpSum P a κ' y0 e k).eval x τ w =
      P.eval x (cpt x a + cpt x κ' * τ ^ e) (cpt x y0 + τ ^ k * w) := by
  unfold blowUpSum
  rw [CurvePoly.eval_foldr (fun j => CurvePoly.smul (ClosedFormComplexPolynomial.subst
      (ClosedFormComplexPolynomial.add (ClosedFormComplexPolynomial.ofExpr a)
        (ClosedFormComplexPolynomial.mul (ClosedFormComplexPolynomial.ofExpr κ')
          (ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar e))) (P.coeffAt j))
      (CurvePoly.pow ⟨1, fun i => if i.val = 0 then ClosedFormComplexPolynomial.ofExpr y0
        else ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar k⟩ j))]
  rw [P.eval_eq_range]
  have : ∀ f : ℕ → ℂ, ((List.range (P.deg + 1)).map f).sum = ∑ i ∈ Finset.range (P.deg + 1), f i :=
    fun f => rfl
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CurvePoly.eval_smul, CurvePoly.eval_pow, eval_Ypoly, cpolyAt_subst, CurvePoly.cval_eq_coeffAt]
  simp only [cpolyAt_add, cpolyAt_mul, cpolyAt_ofExpr, cpolyAt_pow, cpolyAt_zVar]

theorem foldl_min_le (L : List ℕ) :
    ∀ a : ℕ, L.foldl min a ≤ a ∧ ∀ x ∈ L, L.foldl min a ≤ x := by
  induction L with
  | nil => intro a; simp
  | cons b L ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (min a b)
    refine ⟨le_trans h1 (min_le_left a b), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans h1 (min_le_right a x)
    · exact h2 x hx

/-- The monomial with `N` powers of the base variable divided out. -/
def lowMono (N : ℕ) (t : CandidateMonomial (CandidateKept n)) : CandidateMonomial (CandidateKept n) :=
  ⟨t.coeff, fun i => if i = none then t.powers i - N else t.powers i⟩

theorem eval_map_lowMono (τ : ℂ) (x : Fin n → ℝ) (N : ℕ) (L : List (CandidateMonomial (CandidateKept n)))
    (hL : ∀ t ∈ L, N ≤ t.powers none) :
    τ ^ N * CandidatePolynomial.eval (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim τ (fun j => (x j : ℂ))) (L.map (lowMono N)) =
    CandidatePolynomial.eval (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim τ (fun j => (x j : ℂ))) L := by
  induction L with
  | nil => simp [CandidatePolynomial.eval]
  | cons t L ih =>
    have := ih (fun s hs => hL s (List.mem_cons_of_mem _ hs))
    have ht := hL t (List.mem_cons_self ..)
    have hmono : τ ^ N * CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim τ (fun j => (x j : ℂ))) (lowMono N t) =
        CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim τ (fun j => (x j : ℂ))) t := by
      have e1 : ∏ i : Option (Fin n), (i.elim τ (fun j => (x j : ℂ))) ^
          (if i = none then t.powers i - N else t.powers i) =
          τ ^ (t.powers none - N) * ∏ j : Fin n, (x j : ℂ) ^ (t.powers (some j)) := by
        rw [Fintype.prod_option]; simp
      have e2 : ∏ i : Option (Fin n), (i.elim τ (fun j => (x j : ℂ))) ^ (t.powers i) =
          τ ^ (t.powers none) * ∏ j : Fin n, (x j : ℂ) ^ (t.powers (some j)) := by
        rw [Fintype.prod_option]; simp
      unfold CandidatePolynomial.evalMonomial lowMono
      dsimp only
      rw [e1, e2, show t.powers none = (t.powers none - N) + N from (Nat.sub_add_cancel ht).symm]
      simp only [Nat.add_sub_cancel, pow_add]
      ring
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons, List.map_map] at this ⊢
    rw [mul_add, this]
    first | rw [hmono] | (simp only [Function.comp_apply] at hmono ⊢; rw [hmono])

theorem CurvePoly.divLow_eval (T : CurvePoly n) (x : Fin n → ℝ) (τ w : ℂ) :
    τ ^ T.divLow.2 * T.divLow.1.eval x τ w = T.eval x τ w := by
  have hN : ∀ k : Fin (T.deg + 1), ∀ t ∈ CandidatePolynomial.normalize (T.coeff k).realCoefficients ++
      CandidatePolynomial.normalize (T.coeff k).imagCoefficients, T.lowOrder ≤ t.powers none := by
    intro k t ht
    unfold CurvePoly.lowOrder
    set ms : List ℕ := (List.finRange (T.deg + 1)).flatMap fun k =>
      (CandidatePolynomial.normalize (T.coeff k).realCoefficients ++
        CandidatePolynomial.normalize (T.coeff k).imagCoefficients).map fun t => t.powers none with hms
    have hmem : t.powers none ∈ ms := by
      rw [hms, List.mem_flatMap]
      exact ⟨k, List.mem_finRange k, List.mem_map.mpr ⟨t, ht, rfl⟩⟩
    exact (foldl_min_le ms (ms.headD 0)).2 _ hmem
  have hk : ∀ k : Fin (T.deg + 1),
      τ ^ T.divLow.2 * cpolyAt (T.divLow.1.coeff k) x τ = cpolyAt (T.coeff k) x τ := by
    intro k
    have hc : T.divLow.1.coeff k = ⟨(CandidatePolynomial.normalize (T.coeff k).realCoefficients).map
        (lowMono T.lowOrder),
        (CandidatePolynomial.normalize (T.coeff k).imagCoefficients).map (lowMono T.lowOrder)⟩ := rfl
    have hr := eval_map_lowMono τ x T.lowOrder (CandidatePolynomial.normalize (T.coeff k).realCoefficients)
      (fun t ht => hN k t (List.mem_append_left _ ht))
    have hi := eval_map_lowMono τ x T.lowOrder (CandidatePolynomial.normalize (T.coeff k).imagCoefficients)
      (fun t ht => hN k t (List.mem_append_right _ ht))
    rw [CandidatePolynomial.eval_normalize] at hr hi
    have hd : T.divLow.2 = T.lowOrder := rfl
    rw [hc, hd]
    unfold cpolyAt
    dsimp only
    linear_combination hr + Complex.I * hi
  show τ ^ T.divLow.2 * ∑ k : Fin (T.deg + 1), cpolyAt (T.divLow.1.coeff k) x τ * w ^ (k : ℕ) =
    ∑ k : Fin (T.deg + 1), cpolyAt (T.coeff k) x τ * w ^ (k : ℕ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, hk k]

/-- T3b: the blow-up evaluates as stated. -/
theorem CurvePoly.blowUp_eval_proved {n : ℕ} (P : CurvePoly n) (a κ' y0 : ClosedFormComplexExpr n)
    (e k : ℕ) (x : Fin n → ℝ) (τ w : ℂ) (hτ : τ ≠ 0) :
    τ ^ (P.blowUp a κ' y0 e k).2 * (P.blowUp a κ' y0 e k).1.eval x τ w =
      P.eval x (⟨sturmScalarValue x a.realPart, sturmScalarValue x a.imagPart⟩ +
          ⟨sturmScalarValue x κ'.realPart, sturmScalarValue x κ'.imagPart⟩ * τ ^ e)
        (⟨sturmScalarValue x y0.realPart, sturmScalarValue x y0.imagPart⟩ + τ ^ k * w) := by
  rw [CurvePoly.blowUp_eq, CurvePoly.divLow_eval, eval_blowUpSum]
  rfl

end

end CatalanCore.Uniform.Decay.Machine
