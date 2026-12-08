module

public import CatalanCore.Uniform.Decay.Machine.Eval.Poly
public import CatalanCore.Uniform.Decay.Machine.Berkowitz
public import CatalanCore.Uniform.Decay.Machine.SylvesterEntries
public import CatalanCore.Uniform.Decay.Machine.Pellet
public import CatalanCore.Uniform.Decay.Machine.TaylorBalls
public import CatalanCore.Uniform.Decay.Machine.PelletBalls
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

/-!# DF05 restated: the singular set and its cluster-aware ball cover (PERIOD-SPEC §10.12.3, §10.13.2)

`W = lead · discr · resDen` as a polynomial in `z` with closed-form coefficients. The ball root cover of
`W` is cluster-aware (a multiple root is one disc with its multiplicity), checked by Pellet's criterion
(T62), and no root is missed because `Σ count = deg W` (T63).

Determinants are computed by the division-free Samuelson-Berkowitz recursion (`Berkowitz.detB`, `n^4`
ring operations), proved equal to `Matrix.det` (`Berkowitz.detB_spec`) and fed with entrywise copies of
Mathlib's `Polynomial.sylvesterDeriv` (so `discPoly` is exactly `Polynomial.discr`) and
`Polynomial.sylvester` (so `resDenPoly` is exactly `Polynomial.resultant` at the formal degrees).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign (ClosedFormComplexPolynomial)
open CatalanCore.Uniform.Decay.Machine.Eval

/-! ## `W` as a closed-form polynomial (D320) -/

section Det

variable {n : ℕ}

abbrev CFP (n : ℕ) := ClosedFormComplexPolynomial n

/-- Raw ring operations on closed-form polynomials, for the division-free determinant
(`Berkowitz.detB`); their laws are the evaluation lemmas `cfp_ev_*` below. -/
instance cfpZero : Zero (CFP n) := ⟨ClosedFormComplexPolynomial.zero⟩
instance cfpOne : One (CFP n) := ⟨ClosedFormComplexPolynomial.one⟩
instance cfpAdd : Add (CFP n) := ⟨ClosedFormComplexPolynomial.add⟩
instance cfpMul : Mul (CFP n) := ⟨ClosedFormComplexPolynomial.mul⟩
instance cfpNeg : Neg (CFP n) := ⟨ClosedFormComplexPolynomial.neg⟩

/-! ### Evaluation of the raw operations -/

theorem eval_neg_cfp {σ : Type} [Fintype σ] (V : σ → ℂ) (p : CandidatePolynomial σ) :
    CandidatePolynomial.eval (Rat.castHom ℂ) V (CandidatePolynomial.neg p) =
      -CandidatePolynomial.eval (Rat.castHom ℂ) V p := by
  induction p with
  | nil => simp [CandidatePolynomial.neg, CandidatePolynomial.eval]
  | cons t p ih =>
    change CandidatePolynomial.evalMonomial (Rat.castHom ℂ) V ⟨-t.coeff, t.powers⟩ +
      CandidatePolynomial.eval (Rat.castHom ℂ) V (CandidatePolynomial.neg p) =
      -(CandidatePolynomial.evalMonomial (Rat.castHom ℂ) V t +
        CandidatePolynomial.eval (Rat.castHom ℂ) V p)
    rw [ih]
    simp [CandidatePolynomial.evalMonomial, add_comm]

theorem eval_smul_cfp {σ : Type} [Fintype σ] (V : σ → ℂ) (q : ℚ) (p : CandidatePolynomial σ) :
    CandidatePolynomial.eval (Rat.castHom ℂ) V (p.map fun t => ⟨q * t.coeff, t.powers⟩) =
      (q : ℂ) * CandidatePolynomial.eval (Rat.castHom ℂ) V p := by
  induction p with
  | nil => simp [CandidatePolynomial.eval]
  | cons t p ih =>
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons] at ih ⊢
    simp only [CandidatePolynomial.evalMonomial, map_mul]
    rw [ih]; simp only [Rat.coe_castHom]; ring

theorem cfp_ev_zero (x : Fin n → ℝ) (z : ℂ) : cpolyAt (0 : CFP n) x z = 0 := by
  show cpolyAt (ClosedFormComplexPolynomial.zero : CFP n) x z = 0
  simp [cpolyAt, ClosedFormComplexPolynomial.zero, CandidatePolynomial.eval]

theorem cpolyAt_zero_cl (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (ClosedFormComplexPolynomial.zero : CFP n) x z = 0 := cfp_ev_zero x z

theorem cfp_ev_one (x : Fin n → ℝ) (z : ℂ) : cpolyAt (1 : CFP n) x z = 1 := by
  show cpolyAt (ClosedFormComplexPolynomial.one : CFP n) x z = 1
  simp [cpolyAt, ClosedFormComplexPolynomial.one, CandidatePolynomial.one,
    CandidatePolynomial.eval, CandidatePolynomial.evalMonomial]

theorem cfp_ev_add (x : Fin n → ℝ) (z : ℂ) (p q : CFP n) :
    cpolyAt (p + q) x z = cpolyAt p x z + cpolyAt q x z := by
  show cpolyAt (ClosedFormComplexPolynomial.add p q) x z = _
  simp only [cpolyAt, ClosedFormComplexPolynomial.add, CandidatePolynomial.eval, List.map_append,
    List.sum_append]
  ring

theorem cfp_ev_neg (x : Fin n → ℝ) (z : ℂ) (p : CFP n) :
    cpolyAt (-p) x z = -cpolyAt p x z := by
  show cpolyAt (ClosedFormComplexPolynomial.neg p) x z = _
  simp only [cpolyAt, ClosedFormComplexPolynomial.neg, eval_neg_cfp]
  ring

theorem eval_append_cfp {σ : Type} [Fintype σ] (V : σ → ℂ) (p q : CandidatePolynomial σ) :
    CandidatePolynomial.eval (Rat.castHom ℂ) V (p ++ q) =
      CandidatePolynomial.eval (Rat.castHom ℂ) V p + CandidatePolynomial.eval (Rat.castHom ℂ) V q := by
  simp [CandidatePolynomial.eval]

theorem cfp_ev_mul (x : Fin n → ℝ) (z : ℂ) (p q : CFP n) :
    cpolyAt (p * q) x z = cpolyAt p x z * cpolyAt q x z := by
  have key : ∀ a b c d : ℂ, (a * c + -(b * d)) + Complex.I * (a * d + b * c) =
      (a + Complex.I * b) * (c + Complex.I * d) := by
    intro a b c d
    linear_combination (-(b * d)) * Complex.I_sq
  show cpolyAt (ClosedFormComplexPolynomial.mul p q) x z = _
  unfold cpolyAt ClosedFormComplexPolynomial.mul
  simp only [eval_append_cfp, eval_neg_cfp, CandidatePolynomial.eval_mul]
  exact key _ _ _ _

theorem cfp_ev_smulQ (x : Fin n → ℝ) (z : ℂ) (q : ℚ) (p : CFP n) :
    cpolyAt (ClosedFormComplexPolynomial.smulQ q p) x z = (q : ℂ) * cpolyAt p x z := by
  unfold cpolyAt ClosedFormComplexPolynomial.smulQ
  simp only [eval_smul_cfp]
  ring

/-- `IsEv` for the evaluation at `(x, z)`. -/
theorem cfp_isEv (x : Fin n → ℝ) (z : ℂ) :
    Berkowitz.IsEv (fun p : CFP n => cpolyAt p x z) where
  zero := cfp_ev_zero x z
  one := cfp_ev_one x z
  add := cfp_ev_add x z
  mul := cfp_ev_mul x z
  neg := cfp_ev_neg x z

/-! ### `P(z, ·)` at a point -/

theorem polyAt_coeff_cl (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (m : ℕ) :
    (P.polyAt x z).coeff m = cpolyAt (P.coeffAt m) x z := by
  unfold CurvePoly.polyAt
  show (Polynomial.lcoeff ℂ m) (∑ k : Fin (P.deg + 1), Polynomial.C (cpolyAt (P.coeff k) x z) *
    Polynomial.X ^ (k : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m < P.deg + 1
  · rw [CurvePoly.coeffAt, dif_pos h, Finset.sum_eq_single (⟨m, h⟩ : Fin (P.deg + 1))]
    · simp
    · intro b _ hb
      have : m ≠ b := fun e => hb (Fin.ext e.symm)
      simp [this]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  · rw [CurvePoly.coeffAt, dif_neg h]
    have : ∀ k : Fin (P.deg + 1), m ≠ (k : ℕ) := fun k e => h (e ▸ k.2)
    simp [this, cpolyAt_zero_cl]

theorem polyAt_natDegree_eq_cl (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ)
    (hl : cpolyAt P.lead x z ≠ 0) : (P.polyAt x z).natDegree = P.deg :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (polyAt_natDegree_le P x z)
    (by rw [polyAt_coeff_deg]; exact hl)

/-! ### The Sylvester-with-derivative matrix, entrywise (a copy of Mathlib's `sylvesterDeriv`) -/

/-- A natural-number constant. -/
def natC (k : ℕ) : CFP n := ClosedFormComplexPolynomial.smulQ (k : ℚ) 1

/-- Entry `(i, j)` of `sylvesterDeriv` of `P` (degree `D`), as a closed-form polynomial. -/
def sdEntry (P : CurvePoly n) (i j : ℕ) : CFP n :=
  if i = 2 * P.deg - 2 then
    (if j = P.deg - 2 then 1 else if j = 2 * P.deg - 2 then natC P.deg else 0)
  else if j < P.deg - 1 then
    (if j ≤ i ∧ i ≤ j + P.deg then P.coeffAt (i - j) else 0)
  else
    (if (j - (P.deg - 1)) ≤ i ∧ i ≤ (j - (P.deg - 1)) + (P.deg - 1) then
      ClosedFormComplexPolynomial.smulQ ((i - (j - (P.deg - 1)) + 1 : ℕ) : ℚ)
        (P.coeffAt (i - (j - (P.deg - 1)) + 1))
    else 0)

theorem natC_ev (x : Fin n → ℝ) (z : ℂ) (k : ℕ) : cpolyAt (natC k : CFP n) x z = (k : ℂ) := by
  unfold natC
  rw [cfp_ev_smulQ, cfp_ev_one]; simp

theorem ev_sdEntry (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) (i j : ℕ) :
    cpolyAt (sdEntry P i j) x z = SylvesterEntries.sdC (P.polyAt x z) P.deg i j := by
  unfold sdEntry SylvesterEntries.sdC
  simp only [apply_ite (fun p : CFP n => cpolyAt p x z), cfp_ev_zero, cfp_ev_one, natC_ev,
    cfp_ev_smulQ, polyAt_coeff_cl, Rat.cast_natCast]

/-- Division-free (Berkowitz) determinant of the Sylvester-with-derivative matrix, with the sign of
`Polynomial.discr`: exactly the discriminant of `P(z, ·)` when `lead(z) ≠ 0`. -/
def CurvePoly.discPoly (P : CurvePoly n) : CFP n :=
  let d := Berkowitz.detB (sdEntry P) (P.deg - 1 + P.deg)
  if (P.deg * (P.deg - 1) / 2) % 2 = 0 then d else -d

/-- Entry `(i, j)` of Mathlib's `Polynomial.sylvester f g m k` for coefficient functions `A` (of `f`) and
`B` (of `g`). -/
def sylEntry (A B : ℕ → CFP n) (m k i j : ℕ) : CFP n :=
  if j < m then (if j ≤ i ∧ i ≤ j + k then B (i - j) else 0)
  else if (j - m) ≤ i ∧ i ≤ (j - m) + m then A (i - (j - m)) else 0

/-- Resultant polynomial of two coefficient functions with formal degrees `m`, `k`. -/
def resultantPoly (A B : ℕ → CFP n) (m k : ℕ) : CFP n :=
  Berkowitz.detB (sylEntry A B m k) (m + k)

/-- `Res_y(P, den F'')` with the FORMAL degrees of both (padded). -/
def CurvePoly.resDenPoly (P : CurvePoly n) (R : CurveFun n) : CFP n :=
  resultantPoly P.coeffAt R.den.coeffAt P.deg R.den.deg

/-- `W = lead · discPoly · resDenPoly`. -/
def singularW (P : CurvePoly n) (R : CurveFun n) : CFP n :=
  ClosedFormComplexPolynomial.mul P.lead
    (ClosedFormComplexPolynomial.mul P.discPoly (P.resDenPoly R))

/-- T60 (restated, C2): with `lead(z) ≠ 0`, `discPoly` evaluates to the discriminant of `P(z, ·)`. -/
theorem CurvePoly.discPoly_spec (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ)
    (hl : cpolyAt P.lead x z ≠ 0) : cpolyAt P.discPoly x z = (P.polyAt x z).discr := by
  have hdeg := polyAt_natDegree_eq_cl P x z hl
  have hdet := Berkowitz.detB_spec (cfp_isEv x z) (sdEntry P) (P.deg - 1 + P.deg)
  have hmat : Berkowitz.Mat (fun p : CFP n => cpolyAt p x z) (sdEntry P) 0 (P.deg - 1 + P.deg) =
      Matrix.of fun (i j : Fin (P.deg - 1 + P.deg)) =>
        SylvesterEntries.sdC (P.polyAt x z) P.deg i j := by
    ext i j
    simp [Berkowitz.Mat, ev_sdEntry]
  rw [hmat, ← SylvesterEntries.det_sylvesterDeriv _ _ hdeg] at hdet
  have hsgn : ((-1 : ℂ) ^ ((P.polyAt x z).natDegree * ((P.polyAt x z).natDegree - 1) / 2)) =
      (-1) ^ (P.deg * (P.deg - 1) / 2) := by rw [hdeg]
  unfold Polynomial.discr
  rw [hsgn]
  by_cases hp : (P.deg * (P.deg - 1) / 2) % 2 = 0
  · have hev : Even (P.deg * (P.deg - 1) / 2) := Nat.even_iff.mpr hp
    have h1 : P.discPoly = Berkowitz.detB (sdEntry P) (P.deg - 1 + P.deg) := by
      unfold CurvePoly.discPoly; exact if_pos hp
    rw [h1, hdet, hev.neg_one_pow, mul_one]
  · have hod : Odd (P.deg * (P.deg - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have h1 : P.discPoly = -Berkowitz.detB (sdEntry P) (P.deg - 1 + P.deg) := by
      unfold CurvePoly.discPoly; exact if_neg hp
    rw [h1, cfp_ev_neg, hdet, hod.neg_one_pow]
    ring

theorem ev_sylEntry (x : Fin n → ℝ) (z : ℂ) (A B : ℕ → CFP n) (f g : Polynomial ℂ)
    (hA : ∀ i, cpolyAt (A i) x z = f.coeff i) (hB : ∀ i, cpolyAt (B i) x z = g.coeff i)
    (m k i j : ℕ) :
    cpolyAt (sylEntry A B m k i j) x z = SylvesterEntries.sylC f.coeff g.coeff m k i j := by
  unfold sylEntry SylvesterEntries.sylC
  simp only [apply_ite (fun p : CFP n => cpolyAt p x z), cfp_ev_zero, hA, hB]

/-- `Polynomial.resultant` of the evaluated polynomials, by the division-free determinant. -/
theorem resultantPoly_spec (x : Fin n → ℝ) (z : ℂ) (A B : ℕ → CFP n) (f g : Polynomial ℂ)
    (hA : ∀ i, cpolyAt (A i) x z = f.coeff i) (hB : ∀ i, cpolyAt (B i) x z = g.coeff i)
    (m k : ℕ) : cpolyAt (resultantPoly A B m k) x z = Polynomial.resultant f g m k := by
  have hdet := Berkowitz.detB_spec (cfp_isEv x z) (sylEntry A B m k) (m + k)
  unfold resultantPoly
  rw [hdet, Polynomial.resultant, SylvesterEntries.sylvester_eq]
  congr 1
  ext i j
  simp [Berkowitz.Mat, ev_sylEntry x z A B f g hA hB]

/-- T61: `W(z) ≠ 0` gives `z ∈ base`, and `den F''` and `P(z, ·)` have no common root. -/
theorem singularW_ne_zero_sound (P : CurvePoly n) (R : CurveFun n) (x : Fin n → ℝ) (z : ℂ)
    (h : cpolyAt (singularW P R) x z ≠ 0) :
    z ∈ P.base x ∧ ∀ y, P.eval x z y = 0 → R.den.eval x z y ≠ 0 := by
  have hmul : cpolyAt (singularW P R) x z =
      cpolyAt P.lead x z * (cpolyAt P.discPoly x z * cpolyAt (P.resDenPoly R) x z) := by
    change cpolyAt (P.lead * (P.discPoly * P.resDenPoly R)) x z = _
    rw [cfp_ev_mul, cfp_ev_mul]
  rw [hmul] at h
  have hl : cpolyAt P.lead x z ≠ 0 := left_ne_zero_of_mul h
  have hrest := right_ne_zero_of_mul h
  have hd : cpolyAt P.discPoly x z ≠ 0 := left_ne_zero_of_mul hrest
  have hres : cpolyAt (P.resDenPoly R) x z ≠ 0 := right_ne_zero_of_mul hrest
  have hdeg := polyAt_natDegree_eq_cl P x z hl
  rw [P.discPoly_spec x z hl] at hd
  have hlead := polyAt_coeff_deg P x z
  have hf0 : P.polyAt x z ≠ 0 := fun h0 => hl (by rw [← hlead, h0]; simp)
  refine ⟨⟨hl, ?_⟩, ?_⟩
  · show IsCoprime (P.polyAt x z) (Polynomial.derivative (P.polyAt x z))
    by_cases hD : (P.polyAt x z).natDegree = 0
    · have hc : P.polyAt x z = Polynomial.C ((P.polyAt x z).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hD
      have hP0 : P.deg = 0 := hdeg.symm.trans hD
      have hne : (P.polyAt x z).coeff 0 ≠ 0 := by
        rw [hP0] at hlead; rw [hlead]; exact hl
      have hsep := (Polynomial.separable_C ((P.polyAt x z).coeff 0)).mpr
        (isUnit_iff_ne_zero.mpr hne)
      rwa [← hc] at hsep
    · have hpos : 0 < (P.polyAt x z).degree :=
        Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hD)
      have hrd := Polynomial.resultant_deriv hpos
      have hlc : (P.polyAt x z).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff, hdeg, hlead]; exact hl
      have hnz : Polynomial.resultant (P.polyAt x z) (Polynomial.derivative (P.polyAt x z))
          (P.polyAt x z).natDegree ((P.polyAt x z).natDegree - 1) ≠ 0 := by
        rw [hrd]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hlc) hd
      have hdd : (Polynomial.derivative (P.polyAt x z)).natDegree = (P.polyAt x z).natDegree - 1 :=
        Polynomial.natDegree_derivative _
      have e : Polynomial.resultant (P.polyAt x z) (Polynomial.derivative (P.polyAt x z)) =
          Polynomial.resultant (P.polyAt x z) (Polynomial.derivative (P.polyAt x z))
            (P.polyAt x z).natDegree ((P.polyAt x z).natDegree - 1) := by rw [← hdd]
      by_contra hnc
      exact hnz (e ▸ Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnc⟩)
  · intro y hP hQ
    have hA : ∀ i, cpolyAt (P.coeffAt i) x z = (P.polyAt x z).coeff i :=
      fun i => (polyAt_coeff_cl P x z i).symm
    have hB : ∀ i, cpolyAt (R.den.coeffAt i) x z = (R.den.polyAt x z).coeff i :=
      fun i => (polyAt_coeff_cl R.den x z i).symm
    have hres' := resultantPoly_spec x z P.coeffAt R.den.coeffAt (P.polyAt x z) (R.den.polyAt x z)
      hA hB P.deg R.den.deg
    have hgle : (R.den.polyAt x z).natDegree ≤ R.den.deg := polyAt_natDegree_le R.den x z
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hgle
    have hne : Polynomial.resultant (P.polyAt x z) (R.den.polyAt x z) P.deg R.den.deg ≠ 0 := by
      rw [← hres']; exact hres
    rw [hk] at hne
    have hpad := Polynomial.resultant_add_right_deg (f := P.polyAt x z) (g := R.den.polyAt x z)
      (m := P.deg) (n := (R.den.polyAt x z).natDegree) (k := k) (hg := le_rfl)
    rw [hpad] at hne
    have hfin := right_ne_zero_of_mul hne
    have hdef : Polynomial.resultant (P.polyAt x z) (R.den.polyAt x z) =
        Polynomial.resultant (P.polyAt x z) (R.den.polyAt x z) P.deg
          (R.den.polyAt x z).natDegree := by rw [hdeg]
    have hcop : IsCoprime (P.polyAt x z) (R.den.polyAt x z) := by
      by_contra hnc
      exact hfin (hdef ▸ Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf0, hnc⟩)
    obtain ⟨a, b, hab⟩ := hcop
    have h1 := congrArg (Polynomial.eval y) hab
    have hfy : (P.polyAt x z).eval y = 0 := by rw [polyAt_eval]; exact hP
    have hgy : (R.den.polyAt x z).eval y = 0 := by rw [polyAt_eval]; exact hQ
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hfy, hgy] at h1
    simp at h1

end Det

/-! ## Pellet (T62) -/

/-- Pellet's criterion. With `w_j` the Taylor coefficients of `W` at `c`: `|w_k| r^k > Σ_{j≠k} |w_j| r^j`
gives exactly `k` roots, with multiplicity, in the open disc `|z - c| < r`. -/
theorem pellet (W : Polynomial ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r) (k : ℕ)
    (h : ∑ j ∈ (Finset.range (W.natDegree + 1)).erase k,
        ‖(W.comp (Polynomial.X + Polynomial.C c)).coeff j‖ * r ^ j <
      ‖(W.comp (Polynomial.X + Polynomial.C c)).coeff k‖ * r ^ k) :
    (W.roots.filter fun z => ‖z - c‖ < r).card = k :=
  Pellet.pellet W c r hr k h

/-! ## The cover (D321-D324) -/

/-- A cluster: a disc and the number of roots (with multiplicity) it contains. -/
structure Cluster where
  disc : FBall
  count : ℕ

/-- The coefficients of `W` in `z` on balls over the box, lowest degree first. -/
def zCoeffBalls {n : ℕ} (S : ℕ) (W : CFP n) (xs : Fin n → FBall) : List FBall :=
  let deg := (W.realCoefficients ++ W.imagCoefficients).foldl (fun m t => max m (t.powers none)) 0
  (List.range (deg + 1)).map fun k =>
    let pick := fun (p : CandidatePolynomial (CandidateKept n)) =>
      p.filter fun t => decide (t.powers none = k)
    let one := fun (p : CandidatePolynomial (CandidateKept n)) =>
      evalPolyBall S xs (FBall.one S) ((pick p).map fun t => ⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩)
    FBall.add (one W.realCoefficients) (fballMulI (one W.imagCoefficients))

/-- Untrusted witness: Durand-Kerner on the box midpoint of `W`, then grouping approximate roots whose
discs would overlap into clusters (a multiple root is ONE disc). No soundness. -/
def clustersOf {n : ℕ} (S : ℕ) (st : Settings) (xs : Fin n → FBall) (W : CFP n) : List Cluster :=
  let as := zCoeffBalls S W xs
  let m := as.length - 1
  let tol : ℕ := S / 2 ^ (st.bitsRoute / 4 + 1) + 1
  let zs := dkIter S as st.dkIters
    ((List.range m).map fun i =>
      let w : FBall := FBall.pow S ⟨((cauchyStart S as) * 4) / 10, ((cauchyStart S as) * 9) / 10, 0⟩ (i + 1)
      ⟨w.re / (S : Int) ^ i, w.im / (S : Int) ^ i, 0⟩)
  zs.foldl (fun (cs : List Cluster) z =>
    match cs.findIdx? (fun c => decide ((c.disc.re - z.re).natAbs + (c.disc.im - z.im).natAbs ≤ 3 * tol)) with
    | some i => cs.modify i (fun c => ⟨⟨c.disc.re, c.disc.im, c.disc.rad + tol⟩, c.count + 1⟩)
    | none => cs ++ [⟨⟨z.re, z.im, 2 * tol⟩, 1⟩]) []

/-- Pellet check of one cluster: the Taylor coefficients of `W` at the disc centre are balls over the box;
cluster `i` passes iff `|w_k| r^k > Σ_{j≠k} |w_j| r^j` for `k := count`, decided on ball bounds (all terms
multiplied by `S^(M+1)` so that everything is a natural number). -/
def clusterPellet (S : ℕ) (as : List FBall) (cl : Cluster) : Bool :=
  pelletCheck S (as.length - 1)
    (taylorShift S ⟨cl.disc.re, cl.disc.im, 0⟩ (as.length - 1 + 1) as.reverse) cl.disc.rad cl.count

/-- Pairwise separation of the discs of distinct list positions. -/
def clustersSep : List Cluster → Bool
  | [] => true
  | a :: rest => rest.all (fun b => fballSep a.disc b.disc) && clustersSep rest

/-- The cover check: every cluster passes Pellet, the discs of distinct positions are separated
(max-norm), the leading coefficient of `W` is `ne0`, and `Σ count = M`. -/

def clusterCover.check {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (W : CFP n) (cs : List Cluster) : Bool :=
  let as := zCoeffBalls S W xs
  cs.all (clusterPellet S as) && clustersSep cs &&
  (as.getLast?.getD FBall.zero).ne0 &&
  decide ((cs.map Cluster.count).sum = as.length - 1)

/-- The coefficient of `z^k` of `W` as a closed-form polynomial in which `z` no longer occurs. -/
def CFP.zCoeff {n : ℕ} (W : CFP n) (k : ℕ) : CFP n :=
  let pick := fun (p : CandidatePolynomial (CandidateKept n)) =>
    (p.filter fun t => decide (t.powers none = k)).map fun t =>
      (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n))
  ⟨pick W.realCoefficients, pick W.imagCoefficients⟩

/-- `W(·; x)` as a complex polynomial. -/
noncomputable def CFP.toPolynomial {n : ℕ} (W : CFP n) (x : Fin n → ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range ((W.realCoefficients ++ W.imagCoefficients).foldl
      (fun m t => max m (t.powers none)) 0 + 1),
    Polynomial.C (cpolyAt (W.zCoeff k) x 0) * Polynomial.X ^ k

theorem eval_indep_cfp {n : ℕ} (V V' : CandidateKept n → ℂ) (h : ∀ j, V (some j) = V' (some j)) :
    ∀ (p : CandidatePolynomial (CandidateKept n)), (∀ t ∈ p, t.powers none = 0) →
      CandidatePolynomial.eval (Rat.castHom ℂ) V p = CandidatePolynomial.eval (Rat.castHom ℂ) V' p := by
  intro p
  induction p with
  | nil => intro _; simp [CandidatePolynomial.eval]
  | cons t p ih =>
    intro hp
    have h1 := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    have h0 := hp t (List.mem_cons_self ..)
    simp only [CandidatePolynomial.eval, List.map_cons, List.sum_cons] at h1 ⊢
    rw [h1]
    congr 1
    simp only [CandidatePolynomial.evalMonomial, Fintype.prod_option, h0, pow_zero, one_mul]
    simp [h]

theorem zCoeff_z_indep {n : ℕ} (W : CFP n) (k : ℕ) (x : Fin n → ℝ) (z : ℂ) :
    cpolyAt (W.zCoeff k) x z = cpolyAt (W.zCoeff k) x 0 := by
  unfold cpolyAt CFP.zCoeff
  have hp : ∀ p : CandidatePolynomial (CandidateKept n),
      ∀ t ∈ ((p.filter fun t => decide (t.powers none = k)).map fun t =>
        (⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩ : CandidateMonomial (CandidateKept n))),
        t.powers none = 0 := by
    intro p t ht
    simp only [List.mem_map] at ht
    obtain ⟨u, _, rfl⟩ := ht
    simp
  simp only
  rw [eval_indep_cfp (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ)))
      (fun i : CandidateKept n => i.elim (0 : ℂ) (fun j => (x j : ℂ))) (fun j => rfl) _ (hp _),
    eval_indep_cfp (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ)))
      (fun i : CandidateKept n => i.elim (0 : ℂ) (fun j => (x j : ℂ))) (fun j => rfl) _ (hp _)]

/-- The degree bound of `W` in `z`. -/
def CFP.zdeg {n : ℕ} (W : CFP n) : ℕ :=
  (W.realCoefficients ++ W.imagCoefficients).foldl (fun m t => max m (t.powers none)) 0

theorem toPolynomial_coeff {n : ℕ} (W : CFP n) (x : Fin n → ℝ) (k : ℕ) (hk : k < W.zdeg + 1) :
    (W.toPolynomial x).coeff k = cpolyAt (W.zCoeff k) x 0 := by
  unfold CFP.toPolynomial
  change (Polynomial.lcoeff ℂ k) (∑ k ∈ Finset.range (W.zdeg + 1),
    Polynomial.C (cpolyAt (W.zCoeff k) x 0) * Polynomial.X ^ k) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [hk]

theorem toPolynomial_natDegree_le {n : ℕ} (W : CFP n) (x : Fin n → ℝ) :
    (W.toPolynomial x).natDegree ≤ W.zdeg := by
  unfold CFP.toPolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.mp hk))

theorem forall₂_map_range {α β : Type} {R : α → β → Prop} (f : ℕ → α) (g : ℕ → β) :
    ∀ n, (∀ k, k < n → R (f k) (g k)) →
      List.Forall₂ R ((List.range n).map f) ((List.range n).map g) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [List.range_succ, List.map_append, List.map_append]
    exact List.rel_append (ih fun k hk => h k (by omega))
      (List.Forall₂.cons (h n (by omega)) List.Forall₂.nil)

theorem zCoeffBalls_sound {n S : ℕ} (hS : 0 < S) (W : CFP n) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) :
    List.Forall₂ (fun b v => b.Contains S v) (zCoeffBalls S W xs)
      ((List.range (W.zdeg + 1)).map (W.toPolynomial x).coeff) := by
  unfold zCoeffBalls
  change List.Forall₂ _ ((List.range (W.zdeg + 1)).map fun k => (W.zCoeff k).evalBall S xs (FBall.one S)) _
  refine forall₂_map_range _ _ _ (fun k hk => ?_)
  rw [toPolynomial_coeff W x k hk, ← zCoeff_z_indep W k x 1]
  exact cpolyEvalBall_sound hS (W.zCoeff k) hxs (FBall.one_sound hS)

theorem clustersSep_pairwise : ∀ {cs : List Cluster}, clustersSep cs = true →
    cs.Pairwise (fun a b => fballSep a.disc b.disc = true) := by
  intro cs
  induction cs with
  | nil => intro _; exact List.Pairwise.nil
  | cons a rest ih =>
    intro h
    simp only [clustersSep, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun b hb => h.1 b hb) (ih h.2)

open Classical in
theorem card_filter_union (R : Multiset ℂ) (ps : List (ℂ → Prop))
    (hd : ps.Pairwise (fun p q => ∀ z, p z → q z → False)) :
    (R.filter fun z => ∃ p ∈ ps, p z).card = (ps.map fun p => (R.filter p).card).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hd
    have h1 := ih htail
    have h2 := Multiset.filter_add_filter (fun z => p z) (fun z => ∃ q ∈ ps, q z) R
    have h3 : (R.filter fun z => p z ∧ ∃ q ∈ ps, q z) = 0 := by
      rw [Multiset.filter_eq_nil]
      rintro z _ ⟨hp, q, hq, hqz⟩
      exact hhead q hq z hp hqz
    rw [h3, add_zero] at h2
    have h4 : (R.filter fun z => ∃ q ∈ p :: ps, q z) = R.filter fun z => p z ∨ ∃ q ∈ ps, q z := by
      refine Multiset.filter_congr fun z _ => ?_
      simp
    rw [h4, ← h2, Multiset.card_add, h1]
    simp

open Classical in
/-- T63: every root of `W(·; x)` lies in some cluster disc, each disc has exactly `count` roots, and no root
is missed (`Σ count = M = card roots`). -/
theorem clusterCover_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {W : CFP n} {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {cs : List Cluster}
    (h : clusterCover.check S xs W cs = true) :
    (∀ z, (W.toPolynomial x).eval z = 0 → ∃ cl ∈ cs, cl.disc.Contains S z) ∧
    ∀ cl ∈ cs, ((W.toPolynomial x).roots.filter fun z => cl.disc.Contains S z).card = cl.count := by
  have hF := zCoeffBalls_sound hS W hxs
  set Wp := W.toPolynomial x with hWp
  set D := W.zdeg with hD
  have hlen : (zCoeffBalls S W xs).length = D + 1 := by simpa using hF.length_eq
  simp only [clusterCover.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpell, hsep⟩, hne0⟩, hsum⟩ := h
  have hlast := TaylorBalls.forall₂_getLast hF FBall.zero 0 (FBall.zero_sound S)
  have hcoeffD : Wp.coeff D ≠ 0 := by
    have hc : ((List.range (D + 1)).map Wp.coeff).getLast?.getD 0 = Wp.coeff D := by
      simp [List.range_succ]
    rw [hc] at hlast
    exact FBall.ne0_sound hS hlast hne0
  have hdeg : Wp.natDegree = D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (toPolynomial_natDegree_le W x) hcoeffD
  have hWp0 : Wp ≠ 0 := fun h0 => hcoeffD (by rw [h0]; simp)
  have hMD : (zCoeffBalls S W xs).length - 1 = D := by omega
  have hcount : ∀ cl ∈ cs, (Wp.roots.filter fun z => cl.disc.Contains S z).card = cl.count := by
    intro cl hcl
    have hp := hpell cl hcl
    unfold clusterPellet at hp
    rw [hMD] at hp
    have := PelletBalls.pelletCheck_sound hS Wp D (le_of_eq hdeg) (zCoeffBalls S W xs) hF
      ⟨cl.disc.re, cl.disc.im, 0⟩ cl.disc.rad cl.count hp
    exact this
  refine ⟨?_, hcount⟩
  have hdisj : (cs.map fun cl => fun z => cl.disc.Contains S z).Pairwise
      (fun p q => ∀ z, p z → q z → False) := by
    rw [List.pairwise_map]
    exact (clustersSep_pairwise hsep).imp fun hab z ha hb => fballSep_not_both hS hab ha hb
  have hu := card_filter_union Wp.roots _ hdisj
  have hsumcard : ((cs.map fun cl => fun z => cl.disc.Contains S z).map
      fun p => (Wp.roots.filter p).card).sum = Wp.roots.card := by
    rw [List.map_map]
    have : ((fun p : ℂ → Prop => (Wp.roots.filter p).card) ∘ fun cl : Cluster => fun z => cl.disc.Contains S z) =
        fun cl => (Wp.roots.filter fun z => cl.disc.Contains S z).card := rfl
    rw [this, List.map_congr_left (fun cl hcl => hcount cl hcl), hsum, hMD,
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  rw [hsumcard] at hu
  have heq := Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (le_of_eq hu.symm)
  intro z hz
  have hzr : z ∈ Wp.roots := (Polynomial.mem_roots hWp0).mpr hz
  obtain ⟨q, hq, hqz⟩ := Multiset.filter_eq_self.mp heq z hzr
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hq
  exact ⟨cl, hcl, hqz⟩

/-- The clearance of a point ball from the cover: a lower bound of the distance to the singular set. -/
def clearance (S : ℕ) (cs : List Cluster) (z : FBall) : ℕ :=
  (cs.map fun cl =>
    (max (z.re - cl.disc.re).natAbs (z.im - cl.disc.im).natAbs) - z.rad - cl.disc.rad).foldl min
      (S * 1000000)

end CatalanCore.Uniform.Decay.Machine
