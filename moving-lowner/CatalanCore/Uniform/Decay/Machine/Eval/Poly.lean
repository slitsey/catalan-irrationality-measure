module

public import CatalanCore.Uniform.Decay.Machine.Curve
public import CatalanCore.Uniform.Decay.Machine.Period.Lift
public import CatalanCore.Uniform.Decay.Machine.Eval.FixedGate
public import CatalanCore.Uniform.Decay.Machine.Eval.BallKraw
public import CatalanCore.Uniform.Decay.Machine.CurveCalculus
public import CatalanCore.Uniform.Decay.Machine.Eval.CPolyAlg

@[expose] public section

/-!# DF05 restated: ball evaluation of the datum, Krawczyk discs, root covers, marking match
(PERIOD-SPEC §3.4, §9, §10.13)

Everything here is a computed Boolean or a computed ball with one soundness statement. The untrusted
witness `RootCover.generate` (Durand-Kerner on the ball midpoint) has no soundness lemma: `RootCover.check`
is the trusted part.
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormScalarExpr ClosedFormComplexExpr ClosedFormComplexPolynomial)
open CatalanCore.Uniform.Decay.Machine.Eval

/-- Multiplication of a ball by `I`. -/
def fballMulI (a : FBall) : FBall := ⟨-a.im, a.re, a.rad⟩

def fballSum (l : List FBall) : FBall := l.foldl FBall.add FBall.zero

/-- Ball containment (sufficient): `l1` of the centre difference plus the radius fits. -/
def fballSubset (K D : FBall) : Bool :=
  decide ((K.re - D.re).natAbs + (K.im - D.im).natAbs + K.rad ≤ D.rad)

/-- Max-norm separation of two balls (a lower bound of the Euclidean distance of any two points). -/
def fballSep (a b : FBall) : Bool :=
  decide (a.rad + b.rad < max (a.re - b.re).natAbs (a.im - b.im).natAbs)


/-! ## Soundness helpers for the ball combinators -/

theorem fballMulI_sound {S : ℕ} {a : FBall} {z : ℂ} (h : a.Contains S z) :
    (fballMulI a).Contains S (Complex.I * z) := by
  unfold FBall.Contains at *
  have e : Complex.I * z - (fballMulI a).cen S = Complex.I * (z - a.cen S) := by
    apply Complex.ext <;> simp [fballMulI, FBall.cen] <;> ring
  rw [e, norm_mul, Complex.norm_I, one_mul]
  simpa [fballMulI] using h

theorem foldl_add_sound {S : ℕ} {ι : Type} (l : List ι) (bs : ι → FBall) (vs : ι → ℂ)
    (h : ∀ i, (bs i).Contains S (vs i)) :
    ∀ (acc : FBall) (v : ℂ), acc.Contains S v →
      ((l.map bs).foldl FBall.add acc).Contains S (v + (l.map vs).sum) := by
  induction l with
  | nil => intro acc v hv; simpa using hv
  | cons i l ih =>
    intro acc v hv
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have := ih (FBall.add acc (bs i)) (v + vs i) (FBall.add_sound hv (h i))
    rw [show v + (vs i + (l.map vs).sum) = v + vs i + (l.map vs).sum by ring]
    exact this

theorem fballSum_sound {S : ℕ} {ι : Type} (l : List ι) (bs : ι → FBall) (vs : ι → ℂ)
    (h : ∀ i, (bs i).Contains S (vs i)) : (fballSum (l.map bs)).Contains S ((l.map vs).sum) := by
  have := foldl_add_sound l bs vs h FBall.zero 0 (FBall.zero_sound S)
  simpa [fballSum] using this

theorem foldl_mul_sound {S : ℕ} (hS : 0 < S) {ι : Type} (l : List ι) (bs : ι → FBall) (vs : ι → ℂ)
    (h : ∀ i, (bs i).Contains S (vs i)) :
    ∀ (acc : FBall) (v : ℂ), acc.Contains S v →
      (l.foldl (fun a i => FBall.mul S a (bs i)) acc).Contains S (v * (l.map vs).prod) := by
  induction l with
  | nil => intro acc v hv; simpa using hv
  | cons i l ih =>
    intro acc v hv
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have := ih (FBall.mul S acc (bs i)) (v * vs i) (FBall.mul_sound hS hv (h i))
    rw [show v * (vs i * (l.map vs).prod) = v * vs i * (l.map vs).prod by ring]
    exact this

theorem ofFrac_rat_sound {S : ℕ} (hS : 0 < S) (q : ℚ) :
    (FBall.ofFrac S q.num q.den).Contains S (q : ℂ) := by
  have := FBall.ofFrac_sound hS q.num q.den_pos
  rw [Rat.cast_def]
  exact this

theorem fballSep_not_both {S : ℕ} (hS : 0 < S) {a b : FBall} (h : fballSep a b = true) {z : ℂ}
    (ha : a.Contains S z) (hb : b.Contains S z) : False := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  unfold fballSep at h
  have h1 := of_decide_eq_true h
  unfold FBall.Contains at ha hb
  have hd : ‖a.cen S - b.cen S‖ ≤ ((a.rad : ℝ) + b.rad) / S := by
    have e : a.cen S - b.cen S = (z - b.cen S) - (z - a.cen S) := by ring
    rw [e, add_div]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hre := Complex.abs_re_le_norm (a.cen S - b.cen S)
  have him := Complex.abs_im_le_norm (a.cen S - b.cen S)
  simp only [Complex.sub_re, Complex.sub_im, FBall.cen_re, FBall.cen_im] at hre him
  rw [← sub_div, abs_div, abs_of_pos hS'] at hre him
  have h2 : ((a.re - b.re : ℤ) : ℝ) = (a.re : ℝ) - b.re := by push_cast; ring
  have h3 : ((a.im - b.im : ℤ) : ℝ) = (a.im : ℝ) - b.im := by push_cast; ring
  have hre' : |(a.re : ℝ) - b.re| ≤ (a.rad : ℝ) + b.rad := by
    have := hre.trans hd
    rw [div_le_div_iff_of_pos_right hS'] at this
    exact this
  have him' : |(a.im : ℝ) - b.im| ≤ (a.rad : ℝ) + b.rad := by
    have := him.trans hd
    rw [div_le_div_iff_of_pos_right hS'] at this
    exact this
  rw [← h2, ← Int.cast_abs, ← Int.natCast_natAbs] at hre'
  rw [← h3, ← Int.cast_abs, ← Int.natCast_natAbs] at him'
  have hre'' : (a.re - b.re).natAbs ≤ a.rad + b.rad := by exact_mod_cast hre'
  have him'' : (a.im - b.im).natAbs ≤ a.rad + b.rad := by exact_mod_cast him'
  have := max_le hre'' him''
  omega

/-! ## Parameters as balls (D040) -/

/-- The box midpoint ± half width as a ball at scale `S`. -/
def CertifiedParameters.toBalls {n : ℕ} (S : ℕ) (b : CertifiedParameters n) : Fin n → FBall :=
  fun j =>
    let lo := (b.boxes j).lo
    let hi := (b.boxes j).hi
    ⟨(((lo + hi) / 2) * (S : ℚ)).floor, 0, ⌈((hi - lo) / 2) * (S : ℚ)⌉.toNat + 1⟩

theorem CertifiedParameters.toBalls_contains {n : ℕ} {S : ℕ} (hS : 0 < S) {b : CertifiedParameters n}
    {x : Fin n → ℝ} (hx : b.Mem x) : ∀ j, (b.toBalls S j).Contains S (x j) := by
  intro j
  obtain ⟨hlo, hhi⟩ := hx j
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hf1 : ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ) ≤
      ((((b.boxes j).lo : ℝ) + (b.boxes j).hi) / 2) * S := by
    have h2 := Int.floor_le ((((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ))
    have h3 : ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ) ≤
        (((((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    exact h3
  have hf2 : ((((b.boxes j).lo : ℝ) + (b.boxes j).hi) / 2) * S <
      ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ) + 1 := by
    have h2 := Int.lt_floor_add_one ((((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ))
    have h3 : (((((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ) : ℚ) : ℝ) <
        ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ) + 1 := by
      exact_mod_cast h2
    push_cast at h3
    exact h3
  have hc : ((((b.boxes j).hi - (b.boxes j).lo) / 2 * (S : ℚ) : ℚ) : ℝ) ≤
      ((⌈(((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ)⌉.toNat : ℕ) : ℝ) := by
    have h2 := Int.le_ceil ((((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ))
    have h3 : (((((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ) : ℚ) : ℝ) ≤
        ((⌈(((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ)⌉ : ℤ) : ℝ) := by
      exact_mod_cast h2
    have h4 : ((⌈(((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ)⌉ : ℤ) : ℝ) ≤
        ((⌈(((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ)⌉.toNat : ℕ) : ℝ) := by
      have := Int.self_le_toNat (⌈(((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ)⌉)
      exact_mod_cast this
    exact h3.trans h4
  push_cast at hc
  have e : (x j : ℂ) - FBall.cen S (b.toBalls S j) =
      (((x j) - ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [FBall.cen, CertifiedParameters.toBalls] <;> (try rfl)
  unfold FBall.Contains
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  have hxS1 : (x j) * S ≤ (b.boxes j).hi * S := mul_le_mul_of_nonneg_right hhi hS'.le
  have hxS2 : ((b.boxes j).lo : ℝ) * S ≤ (x j) * S := mul_le_mul_of_nonneg_right hlo hS'.le
  have key : |(x j) * S - ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ)| ≤
      ((⌈(((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ)⌉.toNat : ℕ) : ℝ) + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have e2 : (x j) - ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ) / S =
      ((x j) * S - ((⌊(((b.boxes j).lo + (b.boxes j).hi) / 2) * (S : ℚ)⌋ : ℤ) : ℝ)) / S := by
    field_simp
  rw [e2, abs_div, abs_of_pos hS']
  have : ((b.toBalls S j).rad : ℝ) =
      ((⌈(((b.boxes j).hi - (b.boxes j).lo) / 2) * (S : ℚ)⌉.toNat : ℕ) : ℝ) + 1 := by
    simp [CertifiedParameters.toBalls]
  rw [this]
  gcongr

/-! ## Evaluation of closed forms and of `P` on balls (D041) -/


def evalMonomialBall {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (z : FBall)
    (t : CandidateMonomial (CandidateKept n)) : FBall :=
  let c := FBall.ofFrac S t.coeff.num t.coeff.den
  let cx := (List.finRange n).foldl
    (fun acc j => FBall.mul S acc (FBall.pow S (xs j) (t.powers (some j)))) c
  FBall.mul S cx (FBall.pow S z (t.powers none))

/-- A real-coefficient polynomial in `(z, x)` on balls. -/
def evalPolyBall {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (z : FBall)
    (p : CandidatePolynomial (CandidateKept n)) : FBall :=
  fballSum (p.map (evalMonomialBall S xs z))

/-- A scalar closed form (a polynomial in the parameters) on balls. -/
def evalScalarBall {n : ℕ} (S : ℕ) (xs : Fin n → FBall) (p : ClosedFormScalarExpr n) : FBall :=
  fballSum (p.map fun t =>
    (List.finRange n).foldl (fun acc j => FBall.mul S acc (FBall.pow S (xs j) (t.powers j)))
      (FBall.ofFrac S t.coeff.num t.coeff.den))

def _root_.CatalanCore.Uniform.Decay.Class.CurveSign.ClosedFormComplexPolynomial.evalBall {n : ℕ}
    (S : ℕ) (p : ClosedFormComplexPolynomial n) (xs : Fin n → FBall) (z : FBall) : FBall :=
  FBall.add (evalPolyBall S xs z p.realCoefficients)
    (fballMulI (evalPolyBall S xs z p.imagCoefficients))

def _root_.CatalanCore.Uniform.Decay.Class.CurveSign.ClosedFormComplexExpr.evalBall {n : ℕ}
    (S : ℕ) (e : ClosedFormComplexExpr n) (xs : Fin n → FBall) : FBall :=
  FBall.add (evalScalarBall S xs e.realPart) (fballMulI (evalScalarBall S xs e.imagPart))


theorem evalMonomialBall_sound {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {zb : FBall} {z : ℂ} (hz : zb.Contains S z)
    (t : CandidateMonomial (CandidateKept n)) :
    (evalMonomialBall S xs zb t).Contains S
      (CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) t) := by
  unfold evalMonomialBall
  have hcx := foldl_mul_sound hS (List.finRange n)
    (fun j => FBall.pow S (xs j) (t.powers (some j)))
    (fun j => ((x j : ℂ)) ^ (t.powers (some j)))
    (fun j => FBall.pow_sound hS (hxs j) _) _ _ (ofFrac_rat_sound hS t.coeff)
  have hm := FBall.mul_sound hS hcx (FBall.pow_sound hS hz (t.powers none))
  have e : CandidatePolynomial.evalMonomial (Rat.castHom ℂ)
      (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) t =
      (t.coeff : ℂ) * (((List.finRange n).map fun j => ((x j : ℂ)) ^ (t.powers (some j))).prod) *
        z ^ (t.powers none) := by
    rw [← Fin.prod_univ_def]
    simp only [CandidatePolynomial.evalMonomial, Fintype.prod_option, Rat.coe_castHom,
      Option.elim_none, Option.elim_some]
    ring
  rw [e]
  exact hm

theorem evalPolyBall_sound {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {zb : FBall} {z : ℂ} (hz : zb.Contains S z)
    (p : CandidatePolynomial (CandidateKept n)) :
    (evalPolyBall S xs zb p).Contains S
      (CandidatePolynomial.eval (Rat.castHom ℂ)
        (fun i : CandidateKept n => i.elim z (fun j => (x j : ℂ))) p) := by
  unfold evalPolyBall
  exact fballSum_sound p _ _ (fun t => evalMonomialBall_sound hS hxs hz t)

theorem cpolyEvalBall_sound {n S : ℕ} (hS : 0 < S) (p : ClosedFormComplexPolynomial n)
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {zb : FBall} {z : ℂ}
    (hz : zb.Contains S z) : (p.evalBall S xs zb).Contains S (cpolyAt p x z) := by
  unfold ClosedFormComplexPolynomial.evalBall cpolyAt
  exact FBall.add_sound (evalPolyBall_sound hS hxs hz _) (fballMulI_sound (evalPolyBall_sound hS hxs hz _))

theorem evalScalarBall_sound {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) (p : ClosedFormScalarExpr n) :
    (evalScalarBall S xs p).Contains S ((sturmScalarValue x p : ℝ) : ℂ) := by
  unfold evalScalarBall sturmScalarValue
  rw [ofReal_eval_list]
  refine fballSum_sound p _ _ (fun t => ?_)
  have hcx := foldl_mul_sound hS (List.finRange n)
    (fun j => FBall.pow S (xs j) (t.powers j))
    (fun j => ((x j : ℂ)) ^ (t.powers j))
    (fun j => FBall.pow_sound hS (hxs j) _) _ _ (ofFrac_rat_sound hS t.coeff)
  have e : ((CandidatePolynomial.evalMonomial (Rat.castHom ℝ) x t : ℝ) : ℂ) =
      (t.coeff : ℂ) * (((List.finRange n).map fun j => ((x j : ℂ)) ^ (t.powers j)).prod) := by
    rw [← Fin.prod_univ_def]
    simp [CandidatePolynomial.evalMonomial]
  rw [e]
  exact hcx

theorem cexprEvalBall_sound {n S : ℕ} (hS : 0 < S) {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) (e : ClosedFormComplexExpr n) :
    (e.evalBall S xs).Contains S (cpt x e) := by
  unfold ClosedFormComplexExpr.evalBall
  have h := FBall.add_sound (evalScalarBall_sound hS hxs e.realPart)
    (fballMulI_sound (evalScalarBall_sound hS hxs e.imagPart))
  have eq : cpt x e = ((sturmScalarValue x e.realPart : ℝ) : ℂ) +
      Complex.I * ((sturmScalarValue x e.imagPart : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [cpt]
  rw [eq]
  exact h

/-- `P` on balls: `Σ_k coeff k (Z) · y^k`. -/
def CurvePoly.evalBall {n : ℕ} (S : ℕ) (P : CurvePoly n) (xs : Fin n → FBall) (z y : FBall) : FBall :=
  fballSum ((List.finRange (P.deg + 1)).map fun k =>
    FBall.mul S ((P.coeff k).evalBall S xs z) (FBall.pow S y k.val))

/-- `F''` on balls; `none` unless the denominator is certified nonzero. -/
def CurveFun.evalBall? {n : ℕ} (S : ℕ) (R : CurveFun n) (xs : Fin n → FBall) (z y : FBall) :
    Option FBall :=
  FBall.div? S (R.num.evalBall S xs z y) (R.den.evalBall S xs z y)

/-- T12a: one soundness lemma per evaluator. -/
theorem CurvePoly.evalBall_sound {n : ℕ} {S : ℕ} (hS : 0 < S) (P : CurvePoly n)
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j))
    {zb yb : FBall} {z y : ℂ} (hz : zb.Contains S z) (hy : yb.Contains S y) :
    (P.evalBall S xs zb yb).Contains S (P.eval x z y) := by
  unfold CurvePoly.evalBall CurvePoly.eval
  rw [Fin.sum_univ_def]
  exact fballSum_sound _ _ _ (fun k =>
    FBall.mul_sound hS (cpolyEvalBall_sound hS (P.coeff k) hxs hz) (FBall.pow_sound hS hy k.val))

theorem CurveFun.evalBall?_sound {n : ℕ} {S : ℕ} (hS : 0 < S) (R : CurveFun n)
    {xs : Fin n → FBall} {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j))
    {zb yb : FBall} {z y : ℂ} (hz : zb.Contains S z) (hy : yb.Contains S y) {r : FBall}
    (h : R.evalBall? S xs zb yb = some r) :
    R.den.eval x z y ≠ 0 ∧ r.Contains S (R.value x z y) := by
  unfold CurveFun.evalBall? at h
  exact FBall.div?_sound hS (R.num.evalBall_sound hS hxs hz hy) (R.den.evalBall_sound hS hxs hz hy) h

/-! ## Krawczyk contraction on a disc (D042, T10a) -/

/-- Krawczyk contraction for the root in `y`, uniformly over `(x, z) ∈ (xs, Z)`: with `c` the centre of
`D`, `a := P(Z, c)`, `d := P_y(Z, c)`, `Dy := P_y(Z, D)`, `K := c - a/d + (1 - Dy/d)(D - c)`; accept iff
`K ⊆ D` and `|1 - Dy/d| < 1`. -/

def krawczykDisc {n : ℕ} (S : ℕ) (P : CurvePoly n) (xs : Fin n → FBall) (Z D : FBall) : Bool :=
  let c : FBall := ⟨D.re, D.im, 0⟩
  let Py := P.pder .y
  match FBall.inv? S (Py.evalBall S xs Z c) with
  | none => false
  | some di =>
    let a := P.evalBall S xs Z c
    let Dy := Py.evalBall S xs Z D
    let w := FBall.sub (FBall.one S) (FBall.mul S Dy di)
    let K := FBall.add (FBall.sub c (FBall.mul S a di)) (FBall.mul S w (FBall.sub D c))
    fballSubset K D && decide (w.l1 + w.rad < S)

/-- The Krawczyk check gives, uniformly over `(x, z) ∈ (xs, Z)`, the root `r` in `D`, simple, with the
explicit error bound used for the continuity of the root. -/
theorem krawczykDisc_data {n : ℕ} {S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {Z D : FBall} (h : krawczykDisc S P xs Z D = true) :
    ∃ C : ℝ, ∀ {x : Fin n → ℝ}, (∀ j, (xs j).Contains S (x j)) → ∀ {z : ℂ}, Z.Contains S z →
      ∃ r, D.Contains S r ∧ P.eval x z r = 0 ∧
        (∀ y, D.Contains S y → P.eval x z y = 0 → y = r) ∧
        (∀ y, D.Contains S y → P.eval x z y = 0 → (P.pder .y).eval x z y ≠ 0) ∧
        ∀ y, D.Contains S y → ‖y - r‖ ≤ ‖P.eval x z y‖ * C := by
  unfold krawczykDisc at h
  dsimp only at h
  generalize hdi : FBall.inv? S ((P.pder .y).evalBall S xs Z ⟨D.re, D.im, 0⟩) = o at h
  cases o with
  | none => simp at h
  | some di =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hsub, hw⟩ := h
    unfold fballSubset at hsub
    have hK := of_decide_eq_true hsub
    have hw' := of_decide_eq_true hw
    refine ⟨(((di.l1 + di.rad : ℕ) : ℝ) / S) / (1 - (((krW S ((P.pder .y).evalBall S xs Z D) di).l1 +
      (krW S ((P.pder .y).evalBall S xs Z D) di).rad : ℕ) : ℝ) / S), fun {x} hxs {z} hZ => ?_⟩
    have hc : (⟨D.re, D.im, 0⟩ : FBall).Contains S (D.cen S) := FBall.contains_cen hS _
    have hdv := (P.pder .y).evalBall_sound hS hxs hZ hc
    obtain ⟨hd0, hdi'⟩ := FBall.inv?_sound hS hdv hdi
    have ha := P.evalBall_sound hS hxs hZ hc
    have hDy : ∀ η, D.Contains S η →
        ((P.pder .y).evalBall S xs Z D).Contains S ((P.pder .y).eval x z η) :=
      fun η hη => (P.pder .y).evalBall_sound hS hxs hZ hη
    exact krawczyk_disc (f := fun y => P.eval x z y) (f' := fun y => (P.pder .y).eval x z y)
      hS (fun y => CurvePoly.hasDerivAt_eval_y P x z y) ha hd0 hdi' hDy hK hw'

/-- T10a: Banach: unique root in `D` for every `(x, z)` in `(xs, Z)`, and it is simple. -/
theorem krawczykDisc_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {Z D : FBall} {z : ℂ}
    (hZ : Z.Contains S z) (h : krawczykDisc S P xs Z D = true) :
    (∃! y, D.Contains S y ∧ P.eval x z y = 0) ∧
      ∀ y, D.Contains S y → P.eval x z y = 0 → (P.pder .y).eval x z y ≠ 0 := by
  obtain ⟨C, hC⟩ := krawczykDisc_data hS h
  obtain ⟨r, hrD, hr0, huniq, hsimple, -⟩ := hC hxs hZ
  exact ⟨⟨r, ⟨hrD, hr0⟩, fun y hy => huniq y hy.1 hy.2⟩, hsimple⟩

/-! ## Root covers (D043-D046, T10) -/

/-- `m` pairwise disjoint contracting discs: the root cover over a base ball. -/
structure RootCover (m : ℕ) where
  discs : Fin m → FBall

/-- Horner evaluation of ball coefficients (lowest first) at a ball. -/
def hornerBall (S : ℕ) (as : List FBall) (y : FBall) : FBall :=
  as.foldr (fun a acc => FBall.add a (FBall.mul S y acc)) FBall.zero

/-- The coefficients of `P(Z, ·)` on balls, lowest first. -/
def CurvePoly.coeffBalls {n : ℕ} (S : ℕ) (P : CurvePoly n) (xs : Fin n → FBall) (Z : FBall) :
    List FBall :=
  (List.finRange (P.deg + 1)).map fun k => (P.coeff k).evalBall S xs Z

/-- One Durand-Kerner step on the ball centres (untrusted). -/
def dkStep (S : ℕ) (as : List FBall) (zs : List FBall) : List FBall :=
  let lead := as.getLast?.getD FBall.zero
  (List.range zs.length).map fun i =>
    let zi := zs.getD i FBall.zero
    let zi0 : FBall := ⟨zi.re, zi.im, 0⟩
    let den := (List.range zs.length).foldl
      (fun acc j => if j = i then acc else
        let zj := zs.getD j FBall.zero
        FBall.mul S acc (FBall.sub zi0 ⟨zj.re, zj.im, 0⟩)) lead
    match FBall.div? S (hornerBall S as zi0) den with
    | none => zi0
    | some q => FBall.sub zi0 ⟨q.re, q.im, 0⟩

def dkIter (S : ℕ) (as : List FBall) : ℕ → List FBall → List FBall
  | 0, zs => zs
  | k + 1, zs => dkIter S as k (dkStep S as zs)

/-- Cauchy-type starting radius (untrusted), in units `1/S`. -/
def cauchyStart (S : ℕ) (as : List FBall) : ℕ :=
  match as.getLast? with
  | none => S
  | some lead =>
    let low := (max lead.re.natAbs lead.im.natAbs) - lead.rad
    let tot := (as.dropLast.map fun a => a.l1 + a.rad).sum
    S + tot * S / max 1 low

/-- Untrusted witness: Durand-Kerner on the ball midpoint, `st.dkIters` rounds, from the Cauchy circle;
radii from one Newton step. NO soundness lemma. -/
def RootCover.generate {n : ℕ} (S : ℕ) (st : Settings) (P : CurvePoly n) (xs : Fin n → FBall)
    (Z : FBall) : RootCover P.deg :=
  let as := P.coeffBalls S xs Z
  let R : Int := (cauchyStart S as : ℕ)
  let start : List FBall := (List.range P.deg).map fun i =>
    let w : FBall := FBall.pow S ⟨(R * 4) / 10, (R * 9) / 10, 0⟩ (i + 1)
    ⟨w.re / (S : Int) ^ i, w.im / (S : Int) ^ i, 0⟩
  let zs := dkIter S as st.dkIters start
  let dP := (List.range P.deg).map fun k => FBall.mulInt ((k + 1 : ℕ) : Int) (as.getD (k + 1) FBall.zero)
  ⟨fun i =>
    let zi := zs.getD i.val FBall.zero
    let zi0 : FBall := ⟨zi.re, zi.im, 0⟩
    match FBall.div? S (hornerBall S as zi0) (hornerBall S dP zi0) with
    | none => zi0
    | some q => ⟨zi.re, zi.im, 2 * (q.l1 + q.rad) + 1⟩⟩

/-- Pairwise max-norm separation of the discs. -/
def pairwiseDisjoint {m : ℕ} (d : Fin m → FBall) : Bool :=
  (List.finRange m).all fun i => (List.finRange m).all fun j =>
    !decide (i.val < j.val) || fballSep (d i) (d j)

/-- The check. -/

def RootCover.check {n : ℕ} (S : ℕ) (P : CurvePoly n) (xs : Fin n → FBall) (Z : FBall)
    (rc : RootCover P.deg) : Bool :=
  (P.lead.evalBall S xs Z).ne0 &&
  (List.finRange _).all (fun i => krawczykDisc S P xs Z (rc.discs i)) &&
  pairwiseDisjoint rc.discs


theorem polyAt_eval {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) :
    (P.polyAt x z).eval y = P.eval x z y := by
  simp [CurvePoly.polyAt, CurvePoly.eval, Polynomial.eval_finsetSum]

theorem polyAt_natDegree_le {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) :
    (P.polyAt x z).natDegree ≤ P.deg := by
  unfold CurvePoly.polyAt
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.2)

theorem polyAt_coeff_deg {n : ℕ} (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) :
    (P.polyAt x z).coeff P.deg = cpolyAt P.lead x z := by
  unfold CurvePoly.polyAt CurvePoly.lead
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last P.deg)]
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro k _ hk
    have : P.deg ≠ (k : ℕ) := fun h => hk (Fin.ext (by simpa using h.symm))
    simp [Polynomial.coeff_C_mul_X_pow, this]
  · simp

/-- T10: the `m` roots of `P(z, ·)` are exactly one per disc, simple; `z ∈ base`. -/
theorem RootCover.check_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {Z : FBall} {z : ℂ} (hZ : Z.Contains S z)
    {rc : RootCover P.deg} (h : rc.check S P xs Z = true) :
    z ∈ P.base x ∧ (∀ i, ∃! y, (rc.discs i).Contains S y ∧ P.eval x z y = 0) ∧
      ∀ y, P.eval x z y = 0 → ∃ i, (rc.discs i).Contains S y := by
  unfold RootCover.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hlead, hall⟩, hdis⟩ := h
  have hlead' : cpolyAt P.lead x z ≠ 0 :=
    FBall.ne0_sound hS (cpolyEvalBall_sound hS P.lead hxs hZ) hlead
  have hper : ∀ i, krawczykDisc S P xs Z (rc.discs i) = true :=
    fun i => List.all_eq_true.1 hall i (List.mem_finRange i)
  have hex : ∀ i, ∃ r, (rc.discs i).Contains S r ∧ P.eval x z r = 0 ∧
      (∀ y, (rc.discs i).Contains S y → P.eval x z y = 0 → y = r) := by
    intro i
    obtain ⟨C, hC⟩ := krawczykDisc_data hS (hper i)
    obtain ⟨r, a, b, c, -, -⟩ := hC hxs hZ
    exact ⟨r, a, b, c⟩
  choose r hrD hr0 huniq using hex
  have hdisj1 : ∀ i j : Fin P.deg, i.val < j.val → ∀ y, (rc.discs i).Contains S y →
      (rc.discs j).Contains S y → False := by
    intro i j hlt y hi hj
    have h1 := List.all_eq_true.1 hdis i (List.mem_finRange i)
    have h2 := List.all_eq_true.1 h1 j (List.mem_finRange j)
    have h3 : fballSep (rc.discs i) (rc.discs j) = true := by simpa [hlt] using h2
    exact fballSep_not_both hS h3 hi hj
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hrj : (rc.discs j).Contains S (r i) := by rw [hij]; exact hrD j
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hdisj1 i j hlt (r i) (hrD i) hrj
    · have hri : (rc.discs i).Contains S (r j) := by rw [← hij]; exact hrD i
      exact hdisj1 j i hlt (r j) (hrD j) hri
  -- the polynomial at `(x, z)`
  have hdeg : (P.polyAt x z).natDegree = P.deg :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (polyAt_natDegree_le P x z)
      (by rw [polyAt_coeff_deg]; exact hlead')
  have hp0 : P.polyAt x z ≠ 0 := fun h0 => hlead' (by rw [← polyAt_coeff_deg, h0]; simp)
  have hroot : ∀ i, r i ∈ (P.polyAt x z).roots := fun i =>
    (Polynomial.mem_roots hp0).2 (by simp [Polynomial.IsRoot, polyAt_eval, hr0 i])
  have hsub : Finset.univ.image r ⊆ (P.polyAt x z).roots.toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact Multiset.mem_toFinset.2 (hroot i)
  have hcardle : (P.polyAt x z).roots.toFinset.card ≤ P.deg :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg.le)
  have hcardimg : (Finset.univ.image r).card = P.deg := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have heq : Finset.univ.image r = (P.polyAt x z).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardimg]; exact hcardle)
  have hcd : (P.polyAt x z).roots.toFinset.card = P.deg := by rw [← heq]; exact hcardimg
  have hnd : (P.polyAt x z).roots.Nodup := by
    have hc : Multiset.card (P.polyAt x z).roots.dedup = (P.polyAt x z).roots.toFinset.card := by
      rw [Finset.card_def, Multiset.toFinset_val]
    have : (P.polyAt x z).roots.dedup = (P.polyAt x z).roots :=
      Multiset.eq_of_le_of_card_le (Multiset.dedup_le _)
        (by rw [hc, hcd]; exact (Polynomial.card_roots' _).trans hdeg.le)
    exact Multiset.dedup_eq_self.1 this
  have hsep : (P.polyAt x z).Separable := by
    first
      | exact (Polynomial.nodup_roots_iff_of_splits hp0 (IsAlgClosed.splits _)).1 hnd
      | exact (Polynomial.nodup_roots_iff_of_splits hp0 (IsAlgClosed.splits_codomain _)).1 hnd
      | exact (Polynomial.nodup_roots_iff_of_splits hp0 (IsAlgClosed.splits_codomain (k := ℂ) _)).1 hnd
  refine ⟨⟨hlead', hsep⟩, fun i => ⟨r i, ⟨hrD i, hr0 i⟩, fun y hy => huniq i y hy.1 hy.2⟩, ?_⟩
  intro y hy
  have hmem : y ∈ (P.polyAt x z).roots :=
    (Polynomial.mem_roots hp0).2 (by simp [Polynomial.IsRoot, polyAt_eval, hy])
  have : y ∈ Finset.univ.image r := by rw [heq]; exact Multiset.mem_toFinset.2 hmem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 this
  exact ⟨i, hrD i⟩

/-- The gap of a cover: a rational lower bound of the least separation (the "rational clearance"). -/
def RootCover.gap {m : ℕ} (S : ℕ) (rc : RootCover m) : ℚ :=
  ((List.finRange m).flatMap fun i => (List.finRange m).filterMap fun j =>
    if i.val < j.val then
      some (((max ((rc.discs i).re - (rc.discs j).re).natAbs
        ((rc.discs i).im - (rc.discs j).im).natAbs : ℕ) : ℚ) - (rc.discs i).rad - (rc.discs j).rad)
    else none).foldl min 1 / (S : ℚ)

/-! ## Marking match (D047, T27) -/

/-- Computed matching of a selector against the cover of its base point `z0` (a closed form); `none` unless
the match is strict (D047, D302, §10.13.1). At a branch or ramified place there is no cover. An `exact`
selector additionally needs the identity check `P(z0, y0) ≡ 0` in the parameters (§9.6). -/
def PlaceSelector.matchDisc {n m : ℕ} (S : ℕ) (P : CurvePoly n) (z0 : ClosedFormComplexExpr n)
    (s : PlaceSelector n) (xs : Fin n → FBall) (rc : RootCover m) : Option (Fin m) :=
  match s with
  | .near c =>
    let cb := c.evalBall S xs
    let up : Fin m → ℕ := fun i => (cb.re - (rc.discs i).re).natAbs + (cb.im - (rc.discs i).im).natAbs +
      cb.rad + (rc.discs i).rad
    let lo : Fin m → ℕ := fun j => (max (cb.re - (rc.discs j).re).natAbs
      (cb.im - (rc.discs j).im).natAbs) - cb.rad - (rc.discs j).rad
    (List.finRange m).find? fun i => (List.finRange m).all fun j => decide (j = i) || decide (up i < lo j)
  | .exact y0 e k =>
    if decide (e = 1 ∧ k = 0) && (P.atPointPoly z0 y0).isZero then
      let yb := y0.evalBall S xs
      (List.finRange m).find? fun i => fballSubset yb (rc.discs i)
    else none
  | .ordinal k a b =>
    let ell : Fin m → ℚ := fun i => a * (rc.discs i).re + b * (rc.discs i).im
    let err : Fin m → ℚ := fun i => (|a| + |b|) * (rc.discs i).rad
    (List.finRange m).find? fun i =>
      ((List.finRange m).filter fun j => decide (j ≠ i) && decide (ell j + err j < ell i - err i)).length = k &&
      (List.finRange m).all fun j => decide (j = i) || decide (ell j + err j < ell i - err i) ||
        decide (ell i + err i < ell j - err j)
  | _ => none

/-- The base point of a place at `x`, if finite. -/
noncomputable def BasePoint.atComplex {n : ℕ} (x : Fin n → ℝ) : BasePoint n → Option ℂ
  | .infinity => none
  | .finite v => some (cpt x v)

theorem RootCover.check_disjoint {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall} {Z : FBall}
    {rc : RootCover P.deg} (h : rc.check S P xs Z = true) :
    ∀ i j : Fin P.deg, i ≠ j → ∀ y, (rc.discs i).Contains S y → (rc.discs j).Contains S y → False := by
  unfold RootCover.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, hdis⟩ := h
  have h1 : ∀ i j : Fin P.deg, i.val < j.val → ∀ y, (rc.discs i).Contains S y →
      (rc.discs j).Contains S y → False := by
    intro i j hlt y hi hj
    have h1 := List.all_eq_true.1 hdis i (List.mem_finRange i)
    have h2 := List.all_eq_true.1 h1 j (List.mem_finRange j)
    have h3 : fballSep (rc.discs i) (rc.discs j) = true := by simpa [hlt] using h2
    exact fballSep_not_both hS h3 hi hj
  intro i j hij y hi hj
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
  · exact h1 i j hlt y hi hj
  · exact h1 j i hlt y hj hi

theorem RootCover.check_simple {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {Z : FBall} {z : ℂ} (hZ : Z.Contains S z)
    {rc : RootCover P.deg} (h : rc.check S P xs Z = true) :
    ∀ i y, (rc.discs i).Contains S y → P.eval x z y = 0 → (P.pder .y).eval x z y ≠ 0 := by
  unfold RootCover.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hall⟩, -⟩ := h
  intro i y hy hy0
  exact (krawczykDisc_sound hS hxs hZ (List.all_eq_true.1 hall i (List.mem_finRange i))).2 y hy hy0

/-- The roots of a checked cover: one per disc, all roots, pairwise distinct. -/
theorem RootCover.exists_roots {n S : ℕ} (hS : 0 < S) {P : CurvePoly n} {xs : Fin n → FBall}
    {x : Fin n → ℝ} (hxs : ∀ j, (xs j).Contains S (x j)) {Z : FBall} {z : ℂ} (hZ : Z.Contains S z)
    {rc : RootCover P.deg} (h : rc.check S P xs Z = true) :
    ∃ r : Fin P.deg → ℂ, (∀ j, (rc.discs j).Contains S (r j) ∧ P.eval x z (r j) = 0) ∧
      (∀ j y, (rc.discs j).Contains S y → P.eval x z y = 0 → y = r j) ∧ Function.Injective r ∧
      (∀ y, P.eval x z y = 0 → ∃ j, (rc.discs j).Contains S y) := by
  obtain ⟨-, hone, hall⟩ := RootCover.check_sound hS hxs hZ h
  have hex : ∀ j, ∃ y, ((rc.discs j).Contains S y ∧ P.eval x z y = 0) ∧
      ∀ y', ((rc.discs j).Contains S y' ∧ P.eval x z y' = 0) → y' = y := fun j => hone j
  choose r hr huniq using hex
  refine ⟨r, hr, fun j y hy hy0 => huniq j y ⟨hy, hy0⟩, ?_, hall⟩
  intro i j hij
  by_contra hne
  exact RootCover.check_disjoint hS h i j hne (r i) (hr i).1 (by rw [hij]; exact (hr j).1)

theorem natAbs_sub_cast (u v : ℤ) : (((u - v).natAbs : ℕ) : ℝ) = |(u : ℝ) - v| := by
  rw [natAbs_cast, Int.cast_sub]

theorem norm_cen_sub_le {S : ℕ} (hS : 0 < S) (a b : FBall) :
    ‖a.cen S - b.cen S‖ ≤ (((a.re - b.re).natAbs + (a.im - b.im).natAbs : ℕ) : ℝ) / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, FBall.cen_re, FBall.cen_im]
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hS', ← add_div, Nat.cast_add,
    natAbs_sub_cast, natAbs_sub_cast]

theorem max_le_norm_cen_sub {S : ℕ} (hS : 0 < S) (a b : FBall) :
    ((max (a.re - b.re).natAbs (a.im - b.im).natAbs : ℕ) : ℝ) / S ≤ ‖a.cen S - b.cen S‖ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have h1 := Complex.abs_re_le_norm (a.cen S - b.cen S)
  have h2 := Complex.abs_im_le_norm (a.cen S - b.cen S)
  simp only [Complex.sub_re, Complex.sub_im, FBall.cen_re, FBall.cen_im] at h1 h2
  rw [← sub_div, abs_div, abs_of_pos hS', div_le_iff₀ hS'] at h1 h2
  rw [Nat.cast_max, div_le_iff₀ hS']
  refine max_le ?_ ?_
  · rw [natAbs_sub_cast]; exact h1
  · rw [natAbs_sub_cast]; exact h2

/-- T27: the root in disc `i` IS the root the selector denotes, for every `x` in the box. -/
theorem PlaceSelector.matchDisc_sound {n : ℕ} {S : ℕ} (hS : 0 < S) {s : PlaceSelector n}
    {P : CurvePoly n} {z0 : ClosedFormComplexExpr n} {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j))
    {Z : FBall} {z : ℂ} (hZ : Z.Contains S z) (hz : z = cpt x z0) {rc : RootCover P.deg} {i : Fin P.deg}
    (hcover : rc.check S P xs Z = true) (hm : s.matchDisc S P z0 xs rc = some i) :
    ∃ y, (rc.discs i).Contains S y ∧ s.IsRootAt P x z y := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨r, hr, huniq, hinj, hall⟩ := RootCover.exists_roots hS hxs hZ hcover
  cases s with
  | atInfinity κ v e k => simp [PlaceSelector.matchDisc] at hm
  | exact y0 e k =>
    unfold PlaceSelector.matchDisc at hm
    split_ifs at hm with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hyc : cpt x y0 ∈ {y | (rc.discs i).Contains S y} := by
        have hp := List.find?_some hm
        unfold fballSubset at hp
        exact contains_of_subset hS (cexprEvalBall_sound hS hxs y0) (of_decide_eq_true hp)
      refine ⟨cpt x y0, hyc, ?_⟩
      show P.eval x z (cpt x y0) = 0 ∧ cpt x y0 = cpt x y0
      refine ⟨?_, rfl⟩
      rw [hz]; exact CurvePoly.exactRoot_of_check P z0 y0 hc.2 x
  | near c =>
    unfold PlaceSelector.matchDisc at hm
    dsimp only at hm
    have hp := List.find?_some hm
    have hcb := cexprEvalBall_sound hS hxs c
    refine ⟨r i, (hr i).1, (hr i).2, fun y' hy' hne => ?_⟩
    obtain ⟨j, hj⟩ := hall y' hy'
    have hyj : y' = r j := huniq j y' hj hy'
    have hji : j ≠ i := by
      intro h; subst h; exact hne hyj
    have hpj := List.all_eq_true.1 hp j (List.mem_finRange j)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hpj
    rcases hpj with h | h
    · exact absurd h hji
    · -- up i < lo j
      set cb := c.evalBall S xs with hcbdef
      have hup : dist (r i) (cpt x c) ≤
          (((cb.re - (rc.discs i).re).natAbs + (cb.im - (rc.discs i).im).natAbs + cb.rad +
            (rc.discs i).rad : ℕ) : ℝ) / S := by
        rw [dist_eq_norm]
        have e : r i - cpt x c = (r i - (rc.discs i).cen S) + ((rc.discs i).cen S - cb.cen S) +
            (cb.cen S - cpt x c) := by ring
        rw [e]
        have t1 : ‖r i - (rc.discs i).cen S‖ ≤ ((rc.discs i).rad : ℝ) / S := (hr i).1
        have t2 := norm_cen_sub_le hS (rc.discs i) cb
        have t3 : ‖cb.cen S - cpt x c‖ ≤ (cb.rad : ℝ) / S := by
          rw [norm_sub_rev]; exact hcb
        have t2' : ‖(rc.discs i).cen S - cb.cen S‖ ≤
            (((cb.re - (rc.discs i).re).natAbs + (cb.im - (rc.discs i).im).natAbs : ℕ) : ℝ) / S := by
          rw [norm_sub_rev]; exact norm_cen_sub_le hS cb (rc.discs i)
        have n1 := norm_add_le ((r i - (rc.discs i).cen S) + ((rc.discs i).cen S - cb.cen S))
          (cb.cen S - cpt x c)
        have n2 := norm_add_le (r i - (rc.discs i).cen S) ((rc.discs i).cen S - cb.cen S)
        push_cast
        rw [add_div, add_div, add_div]
        push_cast at t2'
        rw [add_div] at t2'
        linarith
      have hlo : (((max (cb.re - (rc.discs j).re).natAbs (cb.im - (rc.discs j).im).natAbs : ℕ) : ℝ) -
          cb.rad - (rc.discs j).rad) / S ≤ dist y' (cpt x c) := by
        have e : (rc.discs j).cen S - cb.cen S =
            ((rc.discs j).cen S - y') + (y' - cpt x c) + (cpt x c - cb.cen S) := by ring
        have t1 : ‖(rc.discs j).cen S - y'‖ ≤ ((rc.discs j).rad : ℝ) / S := by
          rw [norm_sub_rev]; exact hj
        have t3 : ‖cpt x c - cb.cen S‖ ≤ (cb.rad : ℝ) / S := hcb
        have t2 := max_le_norm_cen_sub hS cb (rc.discs j)
        have t2' : ‖(rc.discs j).cen S - cb.cen S‖ ≥ ((max (cb.re - (rc.discs j).re).natAbs
            (cb.im - (rc.discs j).im).natAbs : ℕ) : ℝ) / S := by
          rw [norm_sub_rev]; exact t2
        have h4 : ‖(rc.discs j).cen S - cb.cen S‖ ≤ ‖(rc.discs j).cen S - y'‖ + ‖y' - cpt x c‖ +
            ‖cpt x c - cb.cen S‖ := by
          rw [e]
          have n1 := norm_add_le (((rc.discs j).cen S - y') + (y' - cpt x c)) (cpt x c - cb.cen S)
          have n2 := norm_add_le ((rc.discs j).cen S - y') (y' - cpt x c)
          linarith
        rw [dist_eq_norm, sub_div, sub_div]
        linarith
      have hM1 : cb.rad + (rc.discs j).rad < max (cb.re - (rc.discs j).re).natAbs
          (cb.im - (rc.discs j).im).natAbs := by omega
      have hcast : ((max (cb.re - (rc.discs j).re).natAbs (cb.im - (rc.discs j).im).natAbs -
          cb.rad - (rc.discs j).rad : ℕ) : ℝ) = ((max (cb.re - (rc.discs j).re).natAbs
          (cb.im - (rc.discs j).im).natAbs : ℕ) : ℝ) - cb.rad - (rc.discs j).rad := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have hlt' : ((((cb.re - (rc.discs i).re).natAbs + (cb.im - (rc.discs i).im).natAbs + cb.rad +
          (rc.discs i).rad : ℕ)) : ℝ) < ((max (cb.re - (rc.discs j).re).natAbs
          (cb.im - (rc.discs j).im).natAbs - cb.rad - (rc.discs j).rad : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [hcast] at hlt'
      have := div_lt_div_of_pos_right hlt' hS'
      linarith
  | ordinal k a b =>
    unfold PlaceSelector.matchDisc at hm
    dsimp only at hm
    have hp := List.find?_some hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true] at hp
    obtain ⟨hk, hsep⟩ := hp
    let ell : Fin P.deg → ℚ := fun i => a * (rc.discs i).re + b * (rc.discs i).im
    let err : Fin P.deg → ℚ := fun i => (|a| + |b|) * (rc.discs i).rad
    have hsep' : ∀ j, j = i ∨ ell j + err j < ell i - err i ∨ ell i + err i < ell j - err j := by
      intro j
      rcases hsep j with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hk' : ((List.finRange P.deg).filter fun j =>
        decide (j ≠ i) && decide (ell j + err j < ell i - err i)).length = k := hk
    let ℓ : ℂ → ℝ := fun y => (a : ℝ) * y.re + (b : ℝ) * y.im
    have hbound : ∀ j y, (rc.discs j).Contains S y →
        |ℓ y - ((ell j : ℚ) : ℝ) / S| ≤ ((err j : ℚ) : ℝ) / S := by
      intro j y hy
      have h1 : |y.re - ((rc.discs j).re : ℝ) / S| ≤ ((rc.discs j).rad : ℝ) / S :=
        ((Complex.abs_re_le_norm (y - (rc.discs j).cen S)).trans hy)
      have h2 : |y.im - ((rc.discs j).im : ℝ) / S| ≤ ((rc.discs j).rad : ℝ) / S :=
        ((Complex.abs_im_le_norm (y - (rc.discs j).cen S)).trans hy)
      have e : ℓ y - ((ell j : ℚ) : ℝ) / S = (a : ℝ) * (y.re - ((rc.discs j).re : ℝ) / S) +
          (b : ℝ) * (y.im - ((rc.discs j).im : ℝ) / S) := by
        simp only [ℓ, ell]; push_cast; ring
      rw [e]
      have h3 : |(a : ℝ) * (y.re - ((rc.discs j).re : ℝ) / S)| ≤ |(a : ℝ)| * (((rc.discs j).rad : ℝ) / S) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h4 : |(b : ℝ) * (y.im - ((rc.discs j).im : ℝ) / S)| ≤ |(b : ℝ)| * (((rc.discs j).rad : ℝ) / S) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h5 : ((err j : ℚ) : ℝ) / S = |(a : ℝ)| * (((rc.discs j).rad : ℝ) / S) +
          |(b : ℝ)| * (((rc.discs j).rad : ℝ) / S) := by
        simp only [err]; push_cast; ring
      rw [h5]
      exact (abs_add_le _ _).trans (add_le_add h3 h4)
    have hlt_of : ∀ j j', ell j + err j < ell j' - err j' → ∀ y, (rc.discs j).Contains S y →
        ∀ y', (rc.discs j').Contains S y' → ℓ y < ℓ y' := by
      intro j j' hj y hy y' hy'
      have hq : (((ell j + err j : ℚ)) : ℝ) < (((ell j' - err j' : ℚ)) : ℝ) := by exact_mod_cast hj
      push_cast at hq
      have b1 := abs_le.1 (hbound j y hy)
      have b2 := abs_le.1 (hbound j' y' hy')
      have hd : (((ell j : ℚ) : ℝ) + ((err j : ℚ) : ℝ)) / S < (((ell j' : ℚ) : ℝ) - ((err j' : ℚ) : ℝ)) / S :=
        div_lt_div_of_pos_right hq hS'
      rw [add_div] at hd; rw [sub_div] at hd
      linarith [b1.2, b2.1]
    refine ⟨r i, (hr i).1, (hr i).2, ?_⟩
    have hset : {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ (r i)} =
        r '' (↑(Finset.univ.filter fun j => j ≠ i ∧ ell j + err j < ell i - err i) : Set (Fin P.deg)) := by
      ext y'
      constructor
      · rintro ⟨hy0, hlt⟩
        obtain ⟨j, hj⟩ := hall y' hy0
        have hyj : y' = r j := huniq j y' hj hy0
        subst hyj
        have hji : j ≠ i := by
          intro h; subst h; exact lt_irrefl _ hlt
        rcases hsep' j with h | h | h
        · exact absurd h hji
        · exact ⟨j, by simp [hji, h], rfl⟩
        · exact absurd (hlt_of i j h (r i) (hr i).1 (r j) (hr j).1) (not_lt.2 hlt.le)
      · rintro ⟨j, hj, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj
        exact ⟨(hr j).2, hlt_of j i hj.2 (r j) (hr j).1 (r i) (hr i).1⟩
    have hcard : (Finset.univ.filter fun j => j ≠ i ∧ ell j + err j < ell i - err i).card = k := by
      rw [← hk']
      have : (Finset.univ.filter fun j => j ≠ i ∧ ell j + err j < ell i - err i) =
          ((List.finRange P.deg).filter fun j =>
            decide (j ≠ i) && decide (ell j + err j < ell i - err i)).toFinset := by
        ext j; simp
      rw [this, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    show {y' : ℂ | P.eval x z y' = 0 ∧ (a : ℝ) * y'.re + (b : ℝ) * y'.im < (a : ℝ) * (r i).re + (b : ℝ) * (r i).im}.ncard = k
    have hset' : {y' : ℂ | P.eval x z y' = 0 ∧ (a : ℝ) * y'.re + (b : ℝ) * y'.im <
        (a : ℝ) * (r i).re + (b : ℝ) * (r i).im} = _ := hset
    rw [hset', Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hcard]


theorem PlaceSelector.IsRootAt.eval_eq_zero {n : ℕ} {s : PlaceSelector n} {P : CurvePoly n}
    {x : Fin n → ℝ} {z y : ℂ} (h : s.IsRootAt P x z y) : P.eval x z y = 0 := by
  cases s with
  | ordinal k a b => exact h.1
  | near c => exact h.1
  | exact y0 e k => exact h.1
  | atInfinity κ v e k => exact h.elim

/-- The matched selector determines its root: any two roots it selects at the base point agree (the
ordinal branch uses the strict separation of the other discs in `matchDisc`). -/
theorem PlaceSelector.isRootAt_unique {n : ℕ} {S : ℕ} (hS : 0 < S) {s : PlaceSelector n}
    {P : CurvePoly n} {z0 : ClosedFormComplexExpr n} {xs : Fin n → FBall} {x : Fin n → ℝ}
    (hxs : ∀ j, (xs j).Contains S (x j)) {Z : FBall} {z : ℂ} (hZ : Z.Contains S z)
    (hz : z = cpt x z0) {rc : RootCover P.deg} {i : Fin P.deg}
    (hcover : rc.check S P xs Z = true) (hm : s.matchDisc S P z0 xs rc = some i) :
    ∀ y₁ y₂ : ℂ, s.IsRootAt P x z y₁ → s.IsRootAt P x z y₂ → y₁ = y₂ := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  intro y₁ y₂ h1 h2
  cases s with
  | atInfinity κ v e k => simp [PlaceSelector.matchDisc] at hm
  | exact y0 e k => exact h1.2.trans h2.2.symm
  | near c =>
    by_contra hne
    have a := h1.2 y₂ h2.1 (Ne.symm hne)
    have b := h2.2 y₁ h1.1 hne
    exact lt_asymm a b
  | ordinal k a b =>
    obtain ⟨r, hr, huniq, hinj, hall⟩ := RootCover.exists_roots hS hxs hZ hcover
    obtain ⟨y₀, hy₀D, hy₀R⟩ := PlaceSelector.matchDisc_sound hS hxs hZ hz hcover hm
    have hy₀ : y₀ = r i := huniq i y₀ hy₀D (PlaceSelector.IsRootAt.eval_eq_zero hy₀R)
    subst hy₀
    unfold PlaceSelector.matchDisc at hm
    dsimp only at hm
    have hp := List.find?_some hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true] at hp
    obtain ⟨hk, hsep⟩ := hp
    let ell : Fin P.deg → ℚ := fun i => a * (rc.discs i).re + b * (rc.discs i).im
    let err : Fin P.deg → ℚ := fun i => (|a| + |b|) * (rc.discs i).rad
    have hsep' : ∀ j, j = i ∨ ell j + err j < ell i - err i ∨ ell i + err i < ell j - err j := by
      intro j
      rcases hsep j with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    let ℓ : ℂ → ℝ := fun y => (a : ℝ) * y.re + (b : ℝ) * y.im
    have hbound : ∀ j y, (rc.discs j).Contains S y →
        |ℓ y - ((ell j : ℚ) : ℝ) / S| ≤ ((err j : ℚ) : ℝ) / S := by
      intro j y hy
      have h1 : |y.re - ((rc.discs j).re : ℝ) / S| ≤ ((rc.discs j).rad : ℝ) / S :=
        ((Complex.abs_re_le_norm (y - (rc.discs j).cen S)).trans hy)
      have h2 : |y.im - ((rc.discs j).im : ℝ) / S| ≤ ((rc.discs j).rad : ℝ) / S :=
        ((Complex.abs_im_le_norm (y - (rc.discs j).cen S)).trans hy)
      have e : ℓ y - ((ell j : ℚ) : ℝ) / S = (a : ℝ) * (y.re - ((rc.discs j).re : ℝ) / S) +
          (b : ℝ) * (y.im - ((rc.discs j).im : ℝ) / S) := by
        simp only [ℓ, ell]; push_cast; ring
      rw [e]
      have h3 : |(a : ℝ) * (y.re - ((rc.discs j).re : ℝ) / S)| ≤ |(a : ℝ)| * (((rc.discs j).rad : ℝ) / S) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h4 : |(b : ℝ) * (y.im - ((rc.discs j).im : ℝ) / S)| ≤ |(b : ℝ)| * (((rc.discs j).rad : ℝ) / S) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h5 : ((err j : ℚ) : ℝ) / S = |(a : ℝ)| * (((rc.discs j).rad : ℝ) / S) +
          |(b : ℝ)| * (((rc.discs j).rad : ℝ) / S) := by
        simp only [err]; push_cast; ring
      rw [h5]
      exact (abs_add_le _ _).trans (add_le_add h3 h4)
    have hlt_of : ∀ j j', ell j + err j < ell j' - err j' → ∀ y, (rc.discs j).Contains S y →
        ∀ y', (rc.discs j').Contains S y' → ℓ y < ℓ y' := by
      intro j j' hj y hy y' hy'
      have hq : (((ell j + err j : ℚ)) : ℝ) < (((ell j' - err j' : ℚ)) : ℝ) := by exact_mod_cast hj
      push_cast at hq
      have b1 := abs_le.1 (hbound j y hy)
      have b2 := abs_le.1 (hbound j' y' hy')
      have hd : (((ell j : ℚ) : ℝ) + ((err j : ℚ) : ℝ)) / S < (((ell j' : ℚ) : ℝ) - ((err j' : ℚ) : ℝ)) / S :=
        div_lt_div_of_pos_right hq hS'
      rw [add_div] at hd; rw [sub_div] at hd
      linarith [b1.2, b2.1]
    have hfin : ∀ w : ℂ, P.eval x z w = 0 → w ∈ Set.range r := by
      intro w hw
      obtain ⟨j, hj⟩ := hall w hw
      exact ⟨j, (huniq j w hj hw).symm⟩
    have hfinite : ∀ w : ℂ, {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ w}.Finite := fun w =>
      (Set.finite_range r).subset (fun y' hy' => hfin y' hy'.1)
    have hall' : ∀ y : ℂ, (P.eval x z y = 0 ∧
        {y' : ℂ | P.eval x z y' = 0 ∧ (a : ℝ) * y'.re + (b : ℝ) * y'.im < (a : ℝ) * y.re + (b : ℝ) * y.im}.ncard = k) →
        y = r i := by
      rintro y ⟨hy0, hcount⟩
      obtain ⟨j, hj⟩ := hall y hy0
      have hyj : y = r j := huniq j y hj hy0
      by_contra hne
      have hji : j ≠ i := by intro h; subst h; exact hne hyj
      have hcount0 : {y' : ℂ | P.eval x z y' = 0 ∧ (a : ℝ) * y'.re + (b : ℝ) * y'.im <
          (a : ℝ) * (r i).re + (b : ℝ) * (r i).im}.ncard = k := hy₀R.2
      rcases hsep' j with h | h | h
      · exact hji h
      · -- r j is below r i
        have hlt : ℓ (r j) < ℓ (r i) := hlt_of j i h (r j) (hr j).1 (r i) (hr i).1
        have hsub : {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ y} ⊂ {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ (r i)} := by
          refine ⟨fun y' hy' => ⟨hy'.1, ?_⟩, fun hsup => ?_⟩
          · have : ℓ y' < ℓ y := hy'.2
            rw [hyj] at this; exact this.trans hlt
          · have := hsup ⟨(hr j).2, hlt⟩
            rw [hyj] at this
            exact lt_irrefl _ this.2
        have := Set.ncard_lt_ncard hsub (hfinite _)
        have e1 : {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ y}.ncard = k := hcount
        have e2 : {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ (r i)}.ncard = k := hcount0
        omega
      · -- r i is below r j
        have hlt : ℓ (r i) < ℓ (r j) := hlt_of i j h (r i) (hr i).1 (r j) (hr j).1
        have hsub : {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ (r i)} ⊂ {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ y} := by
          refine ⟨fun y' hy' => ⟨hy'.1, ?_⟩, fun hsup => ?_⟩
          · have : ℓ y' < ℓ (r i) := hy'.2
            rw [hyj]; exact this.trans hlt
          · have := hsup ⟨(hr i).2, by rw [hyj]; exact hlt⟩
            exact lt_irrefl _ this.2
        have := Set.ncard_lt_ncard hsub (hfinite _)
        have e1 : {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ y}.ncard = k := hcount
        have e2 : {y' : ℂ | P.eval x z y' = 0 ∧ ℓ y' < ℓ (r i)}.ncard = k := hcount0
        omega
    exact (hall' y₁ h1).trans (hall' y₂ h2).symm

/-! ## The start place (D028, D048, T28) -/

/-- The start base point as a ball. -/
def IntrinsicSolvedCurveData.startBall {n : ℕ} (S : ℕ) (c : IntrinsicSolvedCurveData n)
    (xs : Fin n → FBall) : Option FBall :=
  match c.marking.places[c.marking.startPlace]? with
  | some ⟨.finite v, _⟩ => some (v.evalBall S xs)
  | _ => none

/-- A regular start: the selector matches exactly one disc of the base point's `RootCover`, which carries a
simple root; the base point is no log or kink base. -/

def IntrinsicSolvedCurveData.startSimple {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (xs : Fin n → FBall) : Bool :=
  let S := scaleOf st.bits
  match c.startBall S xs, c.marking.places[c.marking.startPlace]? with
  | some Z, some pl =>
    match pl.base with
    | .finite v =>
      let rc := RootCover.generate S st c.form.poly xs Z
      rc.check S c.form.poly xs Z && (pl.selector.matchDisc S c.form.poly v xs rc).isSome &&
        c.startAwayFromLogs
    | .infinity => false
  | _, _ => false

/-- What `startSimple` proves at a parameter point. -/
def IntrinsicSolvedCurveData.IsSimpleStart {n : ℕ} (c : IntrinsicSolvedCurveData n) (x : Fin n → ℝ)
    (y₀ : ℂ) : Prop :=
  ∃ z₀ pl, c.marking.places[c.marking.startPlace]? = some pl ∧ pl.base.atComplex x = some z₀ ∧
    z₀ ∈ c.form.poly.base x ∧ pl.selector.IsRootAt c.form.poly x z₀ y₀ ∧
    (c.form.poly.pder .y).eval x z₀ y₀ ≠ 0 ∧ c.startAwayFromLogs = true

theorem IntrinsicSolvedCurveData.startSimple_sound {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (h : c.startSimple st (b.toBalls (scaleOf st.bits)) = true)
    {x : Fin n → ℝ} (hx : b.Mem x) : ∃ y₀, c.IsSimpleStart x y₀ := by
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  unfold IntrinsicSolvedCurveData.startSimple at h
  dsimp only at h
  rcases hpl : c.marking.places[c.marking.startPlace]? with _ | pl
  · simp [IntrinsicSolvedCurveData.startBall, hpl] at h
  · rcases pl with ⟨base, sel⟩
    cases base with
    | infinity => simp [IntrinsicSolvedCurveData.startBall, hpl] at h
    | finite v =>
      simp only [IntrinsicSolvedCurveData.startBall, hpl] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hchk, hmatch⟩, haway⟩ := h
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hmatch
      have hZ := cexprEvalBall_sound hS hxs v
      obtain ⟨hbase, -, -⟩ := RootCover.check_sound hS hxs hZ hchk
      obtain ⟨y, hy, hroot⟩ := PlaceSelector.matchDisc_sound hS hxs hZ rfl hchk hi
      refine ⟨y, cpt x v, ⟨.finite v, sel⟩, hpl, rfl, hbase, hroot, ?_, haway⟩
      have hy0 : c.form.poly.eval x (cpt x v) y = 0 := PlaceSelector.IsRootAt.eval_eq_zero hroot
      exact RootCover.check_simple hS hxs hZ hchk i y hy hy0


/-- What `startSimple` gives about the start selector: it determines its root (every selector kind). This is
the ingredient of `StartRootUnique` (Period). -/
theorem IntrinsicSolvedCurveData.startSimple_unique {n : ℕ} (st : Settings) (c : IntrinsicSolvedCurveData n)
    (b : CertifiedParameters n) (h : c.startSimple st (b.toBalls (scaleOf st.bits)) = true)
    {x : Fin n → ℝ} (hx : b.Mem x) :
    ∃ pl z₀, c.marking.places[c.marking.startPlace]? = some pl ∧ pl.base.atComplex x = some z₀ ∧
      ∀ y₁ y₂ : ℂ, pl.selector.IsRootAt c.form.poly x z₀ y₁ → pl.selector.IsRootAt c.form.poly x z₀ y₂ →
        y₁ = y₂ := by
  have hS := scaleOf_pos st.bits
  have hxs := CertifiedParameters.toBalls_contains hS hx
  unfold IntrinsicSolvedCurveData.startSimple at h
  dsimp only at h
  rcases hpl : c.marking.places[c.marking.startPlace]? with _ | pl
  · simp [IntrinsicSolvedCurveData.startBall, hpl] at h
  · rcases pl with ⟨base, sel⟩
    cases base with
    | infinity => simp [IntrinsicSolvedCurveData.startBall, hpl] at h
    | finite v =>
      simp only [IntrinsicSolvedCurveData.startBall, hpl] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hchk, hmatch⟩, haway⟩ := h
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hmatch
      have hZ := cexprEvalBall_sound hS hxs v
      exact ⟨⟨.finite v, sel⟩, cpt x v, (by first | exact hpl | rfl), rfl,
        PlaceSelector.isRootAt_unique hS hxs hZ rfl hchk hi⟩

end CatalanCore.Uniform.Decay.Machine
