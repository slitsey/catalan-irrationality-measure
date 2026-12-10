module

public import CatalanCore.Carried.Sturm.Root
public import CatalanCore.Uniform.Decay.Class.CurveSignRealRootCheck
public import CatalanCore.Uniform.Decay.Class.CurveSignRealCandidate

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Polynomial Set
open scoped BigOperators Function

/-- Endpoint signs for a nonempty signed chain. Index zero is the head polynomial. -/
structure RealSturmCountReceipt (tailLength : ℕ) where
  left : Fin (tailLength + 1) → RatInterval × SignType
  right : Fin (tailLength + 1) → RatInterval × SignType
  count : ℕ

/-- The computable, zero-skipping variation of an accepted endpoint sign list. -/
def sturmReceiptVariation {n : ℕ} (receipt : Fin n → RatInterval × SignType) : ℕ :=
  (List.ofFn fun i ↦ (receipt i).2).signVariations

/-- Check the endpoint signs, exclude zeros of the head at the endpoints,
and compare the two variations as integers. -/
def realSturmCountCheck {n : ℕ} (R : RealSturmCountReceipt n) : Bool :=
  realRootSignReceiptCheck R.left && realRootSignReceiptCheck R.right &&
    decide ((R.left 0).2 ≠ 0 ∧ (R.right 0).2 ≠ 0 ∧
      (sturmReceiptVariation R.left : ℤ) - sturmReceiptVariation R.right = R.count)

/-- Every listed interval binds to the evaluation of its chain polynomial
at the exact endpoint. -/
def sturmEndpointBinding (cs : List (Polynomial ℝ))
    (receipt : Fin cs.length → RatInterval × SignType) (x : ℝ) : Prop :=
  ∀ i, (receipt i).1.Contains ((cs.get i).eval x)

private theorem sturm_variation_of_receipt {cs : List (Polynomial ℝ)}
    {R : Fin cs.length → RatInterval × SignType} {x : ℝ}
    (checked : realRootSignReceiptCheck R = true) (binding : sturmEndpointBinding cs R x) :
    TauCeti.Sturm.signVariationsAt cs x = sturmReceiptVariation R := by
  have hmap : List.ofFn (fun i : Fin cs.length ↦ (cs.get i).eval x) =
      cs.map (Polynomial.eval x) := by
    change List.ofFn ((Polynomial.eval x) ∘ cs.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [TauCeti.Sturm.signVariationsAt_def, ← hmap]
  exact realRootSignReceiptCheck_sound checked _ binding

private theorem sturm_head_ne_zero_of_receipt {p : Polynomial ℝ} {cs : List (Polynomial ℝ)}
    {R : Fin (cs.length + 1) → RatInterval × SignType} {x : ℝ}
    (checked : realRootSignReceiptCheck R = true)
    (headSign : (R 0).2 ≠ 0) (binding : sturmEndpointBinding (p :: cs) R x) :
    p.eval x ≠ 0 := by
  have hcheck : ∀ i, (R i).1.signCheck (R i).2 = true := of_decide_eq_true checked
  have hreal : (R 0).1.Contains (p.eval x) := binding 0
  have hsign := RatInterval.signCheck_sound (hcheck 0) hreal
  intro hz
  rw [hz, sign_zero] at hsign
  exact headSign hsign.symm

private theorem sturm_filter_eq (p : Polynomial ℝ) (a b : ℝ) :
    p.roots.toFinset.filter (fun r ↦ a < r ∧ r < b) = realRootsIn p (Ioo a b) := by
  classical
  apply Finset.ext
  intro x
  simp [realRootsIn]

/-- Checked endpoint variations count all distinct roots of the head polynomial
in the interval. A valid signed chain allows repeated head roots. -/
theorem realSturmCountCheck_sound {p : Polynomial ℝ} {cs : List (Polynomial ℝ)}
    {R : RealSturmCountReceipt cs.length} {a b : ℝ}
    (checked : realSturmCountCheck R = true) (ordered : a < b)
    (chain : TauCeti.Sturm.IsSignedRemainderSeq (p :: cs))
    (seed : TauCeti.Sturm.IsTarskiSeed p 1 (cs.head?.getD 0))
    (left : sturmEndpointBinding (p :: cs) R.left a)
    (right : sturmEndpointBinding (p :: cs) R.right b) :
    (realRootsIn p (Ioo a b)).card = R.count := by
  simp only [realSturmCountCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  rcases checked with ⟨⟨hl, hr⟩, hl0, hr0, hcount⟩
  have hs :
      (TauCeti.Sturm.signVariationsAt (p :: cs) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (p :: cs) b =
      (p.roots.toFinset.filter (fun x ↦ a < x ∧ x < b)).card := by
    simpa using TauCeti.Sturm.sum_sign chain seed ordered
      (sturm_head_ne_zero_of_receipt hl hl0 left) (sturm_head_ne_zero_of_receipt hr hr0 right)
  rw [sturm_variation_of_receipt hl left, sturm_variation_of_receipt hr right,
    sturm_filter_eq] at hs
  exact_mod_cast hs.symm.trans hcount

/-- The same receipt can be bound directly to Mathlib's canonical Sturm chain. -/
theorem realCanonicalSturmCountCheck_sound {p : Polynomial ℝ} {cs : List (Polynomial ℝ)}
    {R : RealSturmCountReceipt cs.length} {a b : ℝ}
    (checked : realSturmCountCheck R = true) (ordered : a < b)
    (canonical : sturmSeq p p.derivative = p :: cs)
    (left : sturmEndpointBinding (p :: cs) R.left a)
    (right : sturmEndpointBinding (p :: cs) R.right b) :
    (realRootsIn p (Ioo a b)).card = R.count := by
  simp only [realSturmCountCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  rcases checked with ⟨⟨hl, hr⟩, hl0, hr0, hcount⟩
  have hs := TauCeti.Sturm.card_roots_toFinset p ordered
    (sturm_head_ne_zero_of_receipt hl hl0 left) (sturm_head_ne_zero_of_receipt hr hr0 right)
  rw [canonical, sturm_variation_of_receipt hl left, sturm_variation_of_receipt hr right,
    sturm_filter_eq] at hs
  exact_mod_cast hs.symm.trans hcount


/-- Sparse polynomials in the abscissa and the exact curve parameters. -/
abbrev SturmPolynomialExpr (n : ℕ) := CandidatePolynomial (CandidateKept n)

/-- A scale can depend on the exact parameters but not on the abscissa. -/
abbrev SturmScalarExpr (n : ℕ) := CandidatePolynomial (Fin n)

noncomputable def sturmSpecialize {n : ℕ} (θ : Fin n → ℝ)
    (p : SturmPolynomialExpr n) : Polynomial ℝ :=
  CandidatePolynomial.eval (Polynomial.C.comp (Rat.castHom ℝ))
    (fun i : CandidateKept n ↦ i.elim Polynomial.X (fun j ↦ Polynomial.C (θ j))) p

noncomputable def sturmScalarValue {n : ℕ} (θ : Fin n → ℝ) (p : SturmScalarExpr n) : ℝ :=
  CandidatePolynomial.eval (Rat.castHom ℝ) θ p

def sturmAsConstant {n : ℕ} (p : SturmScalarExpr n) : SturmPolynomialExpr n :=
  p.map fun t ↦ ⟨t.coeff, fun v ↦ v.elim 0 t.powers⟩

/-- Compare sparse polynomial identities before interpreting any real parameters. -/
def sturmSparseEqCheck {n : ℕ} (p q : SturmPolynomialExpr n) : Bool :=
  (CandidatePolynomial.normalize (p ++ CandidatePolynomial.neg q)).isEmpty

theorem sturmSparseEqCheck_sound {n : ℕ} {p q : SturmPolynomialExpr n}
    (checked : sturmSparseEqCheck p q = true) (θ : Fin n → ℝ) :
    sturmSpecialize θ p = sturmSpecialize θ q :=
  CandidatePolynomial.eval_eq_of_normalize_difference _ _ p q (List.isEmpty_iff.mp checked)

private theorem sturmSpecialize_append {n : ℕ} (θ : Fin n → ℝ) (p q : SturmPolynomialExpr n) :
    sturmSpecialize θ (p ++ q) = sturmSpecialize θ p + sturmSpecialize θ q := by
  simp [sturmSpecialize, CandidatePolynomial.eval]

private theorem sturmSpecialize_mul {n : ℕ} (θ : Fin n → ℝ) (p q : SturmPolynomialExpr n) :
    sturmSpecialize θ (CandidatePolynomial.mul p q) =
      sturmSpecialize θ p * sturmSpecialize θ q :=
  CandidatePolynomial.eval_mul _ _ _ _

private theorem sturmSpecialize_term {n : ℕ} (θ : Fin n → ℝ) (t : CandidateMonomial (CandidateKept n)) :
    CandidatePolynomial.evalMonomial (Polynomial.C.comp (Rat.castHom ℝ))
      (fun i : CandidateKept n ↦ i.elim Polynomial.X (fun j ↦ Polynomial.C (θ j))) t =
        Polynomial.C ((t.coeff : ℝ) * ∏ j, (θ j) ^ t.powers (some j)) *
          Polynomial.X ^ t.powers none := by
  have hprod : (∏ i, (Polynomial.C (θ i)) ^ t.powers (some i)) =
      Polynomial.C (∏ i, (θ i) ^ t.powers (some i)) := by simp only [map_prod, map_pow]
  rw [CandidatePolynomial.evalMonomial, Fintype.prod_option]
  change Polynomial.C (t.coeff : ℝ) *
    (Polynomial.X ^ t.powers none * ∏ i, (Polynomial.C (θ i)) ^ t.powers (some i)) = _
  rw [hprod, mul_comm (Polynomial.X ^ t.powers none), ← mul_assoc, ← map_mul]

private theorem sturmSpecialize_constant {n : ℕ} (θ : Fin n → ℝ) (p : SturmScalarExpr n) :
    sturmSpecialize θ (sturmAsConstant p) = Polynomial.C (sturmScalarValue θ p) := by
  induction p with
  | nil => simp [sturmSpecialize, sturmAsConstant, sturmScalarValue, CandidatePolynomial.eval]
  | cons t p ih =>
      let term : CandidateMonomial (CandidateKept n) := ⟨t.coeff, fun v ↦ v.elim 0 t.powers⟩
      let coeff : ℚ →+* Polynomial ℝ := Polynomial.C.comp (Rat.castHom ℝ)
      let values : CandidateKept n → Polynomial ℝ :=
        fun i ↦ i.elim Polynomial.X (fun j ↦ Polynomial.C (θ j))
      change sturmSpecialize θ ([term] ++ sturmAsConstant p) = _
      rw [sturmSpecialize_append, ih]
      change CandidatePolynomial.evalMonomial coeff values term + 0 +
        Polynomial.C (sturmScalarValue θ p) =
        Polynomial.C (CandidatePolynomial.evalMonomial (Rat.castHom ℝ) θ t + sturmScalarValue θ p)
      rw [sturmSpecialize_term θ term, map_add]
      simp [term, CandidatePolynomial.evalMonomial]

/-- Coefficient identities valid on the normalization locus, with quotient
polynomials witnessing their use in one signed-chain identity. -/
abbrev SturmRelations (n : ℕ) := List (SturmScalarExpr n × SturmPolynomialExpr n)

def SturmRelations.Binds {n : ℕ} (relations : SturmRelations n) (θ : Fin n → ℝ) : Prop :=
  ∀ pair ∈ relations, sturmScalarValue θ pair.1 = 0

def SturmRelations.correction {n : ℕ} : SturmRelations n → SturmPolynomialExpr n
  | [] => []
  | pair :: rest => CandidatePolynomial.mul (sturmAsConstant pair.1) pair.2 ++ correction rest

private theorem sturmRelations_correction_zero {n : ℕ} (θ : Fin n → ℝ)
    (relations : SturmRelations n) (binding : relations.Binds θ) :
    sturmSpecialize θ relations.correction = 0 := by
  induction relations with
  | nil => simp [SturmRelations.correction, sturmSpecialize, CandidatePolynomial.eval]
  | cons pair rest ih =>
      rw [SturmRelations.correction, sturmSpecialize_append, sturmSpecialize_mul,
        sturmSpecialize_constant, binding pair (List.mem_cons_self ..), Polynomial.C_0,
        zero_mul, zero_add]
      exact ih (fun q hq ↦ binding q (List.mem_cons_of_mem _ hq))

def sturmSparseEqCheckMod {n : ℕ} (relations : SturmRelations n)
    (p q : SturmPolynomialExpr n) : Bool :=
  sturmSparseEqCheck p (q ++ relations.correction)

theorem sturmSparseEqCheckMod_sound {n : ℕ} {relations : SturmRelations n}
    {p q : SturmPolynomialExpr n} (checked : sturmSparseEqCheckMod relations p q = true)
    (θ : Fin n → ℝ) (binding : relations.Binds θ) :
    sturmSpecialize θ p = sturmSpecialize θ q := by
  have he := sturmSparseEqCheck_sound checked θ
  rw [sturmSpecialize_append, sturmRelations_correction_zero θ relations binding, add_zero] at he
  exact he


/-- Differentiate in the abscissa without changing any parameter exponent. -/
def sturmDerivative {n : ℕ} (p : SturmPolynomialExpr n) : SturmPolynomialExpr n :=
  p.map fun t ↦
    ⟨t.coeff * (t.powers none : ℚ), fun i ↦ i.elim (t.powers none - 1) (t.powers ∘ some)⟩

theorem sturmSpecialize_derivative {n : ℕ} (θ : Fin n → ℝ) (p : SturmPolynomialExpr n) :
    sturmSpecialize θ (sturmDerivative p) = (sturmSpecialize θ p).derivative := by
  induction p with
  | nil => simp [sturmDerivative, sturmSpecialize, CandidatePolynomial.eval]
  | cons t p ih =>
      let vals : CandidateKept n → Polynomial ℝ :=
        fun i ↦ i.elim Polynomial.X (fun j ↦ Polynomial.C (θ j))
      let coeff := Polynomial.C.comp (Rat.castHom ℝ)
      change CandidatePolynomial.evalMonomial coeff vals
        ⟨t.coeff * (t.powers none : ℚ), fun i ↦ i.elim (t.powers none - 1) (t.powers ∘ some)⟩ +
        sturmSpecialize θ (sturmDerivative p) =
          (CandidatePolynomial.evalMonomial coeff vals t + sturmSpecialize θ p).derivative
      rw [ih, Polynomial.derivative_add, sturmSpecialize_term, sturmSpecialize_term,
        Polynomial.derivative_C_mul_X_pow]
      simp [mul_right_comm]

/-- A finite nonzero test for one nonzero chain polynomial. -/
structure SturmNonzeroReceipt where
  abscissa : ℚ
  enclosure : RatInterval

def SturmNonzeroReceipt.Binds {n : ℕ} (R : SturmNonzeroReceipt) (θ : Fin n → ℝ)
    (p : SturmPolynomialExpr n) : Prop :=
  R.enclosure.Contains ((sturmSpecialize θ p).eval R.abscissa)

private theorem sturm_nonzero_of_receipt {n : ℕ} {R : SturmNonzeroReceipt}
    {θ : Fin n → ℝ} {p : SturmPolynomialExpr n} (checked : R.enclosure.excludesZero = true)
    (binding : R.Binds θ p) : sturmSpecialize θ p ≠ 0 := by
  intro hz
  exact (RatInterval.ne_zero_of_excludesZero checked binding) (by simp [hz])

/-- Two positive exact scales and an exact sparse quotient for a signed identity. -/
structure SturmScaledRemainderReceipt (n : ℕ) where
  leftScale : SturmScalarExpr n
  rightScale : SturmScalarExpr n
  quotient : SturmPolynomialExpr n
  leftEnclosure : RatInterval
  rightEnclosure : RatInterval
  relations : SturmRelations n

def SturmScaledRemainderReceipt.Binds {n : ℕ} (R : SturmScaledRemainderReceipt n)
    (θ : Fin n → ℝ) : Prop :=
  R.leftEnclosure.Contains (sturmScalarValue θ R.leftScale) ∧
    R.rightEnclosure.Contains (sturmScalarValue θ R.rightScale) ∧ R.relations.Binds θ

/-- Verify the scaled recurrence written as a sum, so all normalization is
on rational sparse terms. -/
def sturmRemainderCheck {n : ℕ} (R : SturmScaledRemainderReceipt n)
    (p q r : SturmPolynomialExpr n) : Bool :=
  R.leftEnclosure.strictPositive && R.rightEnclosure.strictPositive &&
    sturmSparseEqCheckMod R.relations
      (CandidatePolynomial.mul (sturmAsConstant R.leftScale) p ++
        CandidatePolynomial.mul (sturmAsConstant R.rightScale) r)
      (CandidatePolynomial.mul R.quotient q)

/-- A checked recurrence is a carried signed remainder identity at the exact parameters. -/
theorem sturmRemainderCheck_sound {n : ℕ} {R : SturmScaledRemainderReceipt n}
    {p q r : SturmPolynomialExpr n} {θ : Fin n → ℝ}
    (checked : sturmRemainderCheck R p q r = true) (binding : R.Binds θ) :
    TauCeti.Sturm.IsRemainder (sturmSpecialize θ p) (sturmSpecialize θ q) (sturmSpecialize θ r) := by
  simp only [sturmRemainderCheck, Bool.and_eq_true] at checked
  have he := sturmSparseEqCheckMod_sound checked.2 θ binding.2.2
  rw [sturmSpecialize_append, sturmSpecialize_mul, sturmSpecialize_mul, sturmSpecialize_mul,
    sturmSpecialize_constant, sturmSpecialize_constant] at he
  exact TauCeti.Sturm.IsRemainder.of_identity _ _ _
    (RatInterval.pos_of_strictPositive checked.1.1 binding.1)
    (RatInterval.pos_of_strictPositive checked.1.2 binding.2.1)
    (eq_sub_iff_add_eq.mpr he)

/-- A finite arithmetic witness of exact termination of a two-entry suffix. -/
structure SturmTerminalReceipt (n : ℕ) where
  scale : SturmScalarExpr n
  enclosure : RatInterval
  quotient : SturmPolynomialExpr n
  relations : SturmRelations n

def SturmTerminalReceipt.Binds {n : ℕ} (R : SturmTerminalReceipt n) (θ : Fin n → ℝ) : Prop :=
  R.enclosure.Contains (sturmScalarValue θ R.scale) ∧ R.relations.Binds θ

def sturmTerminalCheck {n : ℕ} (R : SturmTerminalReceipt n)
    (p q : SturmPolynomialExpr n) : Bool :=
  R.enclosure.excludesZero &&
    sturmSparseEqCheckMod R.relations (CandidatePolynomial.mul (sturmAsConstant R.scale) p)
      (CandidatePolynomial.mul q R.quotient)

theorem sturmTerminalCheck_sound {n : ℕ} {R : SturmTerminalReceipt n}
    {p q : SturmPolynomialExpr n} {θ : Fin n → ℝ}
    (checked : sturmTerminalCheck R p q = true) (binding : R.Binds θ) :
    sturmSpecialize θ q ∣ sturmSpecialize θ p := by
  simp only [sturmTerminalCheck, Bool.and_eq_true] at checked
  have he := sturmSparseEqCheckMod_sound checked.2 θ binding.2
  rw [sturmSpecialize_mul, sturmSpecialize_mul, sturmSpecialize_constant] at he
  have hu : IsUnit (Polynomial.C (sturmScalarValue θ R.scale)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (RatInterval.ne_zero_of_excludesZero checked.1 binding.1))
  exact hu.dvd_mul_left.mp ⟨_, he⟩



/-- Check a seed congruence for the constant query one, with the derivative
computed in the sparse abscissa variable. -/
def sturmSeedCheck {n : ℕ} (R : SturmScaledRemainderReceipt n)
    (p q : SturmPolynomialExpr n) : Bool :=
  R.leftEnclosure.strictPositive && R.rightEnclosure.strictPositive &&
    sturmSparseEqCheckMod R.relations
      (CandidatePolynomial.mul (sturmAsConstant R.leftScale) (sturmDerivative p))
      (CandidatePolynomial.mul R.quotient p ++
        CandidatePolynomial.mul (sturmAsConstant R.rightScale) q)

theorem sturmSeedCheck_sound {n : ℕ} {R : SturmScaledRemainderReceipt n}
    {p q : SturmPolynomialExpr n} {θ : Fin n → ℝ}
    (checked : sturmSeedCheck R p q = true) (binding : R.Binds θ) :
    TauCeti.Sturm.IsTarskiSeed (sturmSpecialize θ p) 1 (sturmSpecialize θ q) := by
  simp only [sturmSeedCheck, Bool.and_eq_true] at checked
  have he := sturmSparseEqCheckMod_sound checked.2 θ binding.2.2
  rw [sturmSpecialize_append, sturmSpecialize_mul, sturmSpecialize_mul, sturmSpecialize_mul,
    sturmSpecialize_constant, sturmSpecialize_constant, sturmSpecialize_derivative] at he
  exact TauCeti.Sturm.IsTarskiSeed.of_identity _ _ _
    (RatInterval.pos_of_strictPositive checked.1.1 binding.1)
    (RatInterval.pos_of_strictPositive checked.1.2 binding.2.1)
    (by simpa only [one_mul] using he)

/-- A finite signed chain certificate. Its indices give exactly the ordered
head and tail checked by the endpoint receipt. -/
inductive SturmChainReceipt (n : ℕ) :
    SturmPolynomialExpr n → List (SturmPolynomialExpr n) → Type
  | singleton {p : SturmPolynomialExpr n} (nonzero : SturmNonzeroReceipt) :
      SturmChainReceipt n p []
  | terminal {p q : SturmPolynomialExpr n} (nonzero : SturmNonzeroReceipt)
      (last : SturmTerminalReceipt n) : SturmChainReceipt n p [q]
  | prepend {p q r : SturmPolynomialExpr n} {cs : List (SturmPolynomialExpr n)}
      (nonzero : SturmNonzeroReceipt) (step : SturmScaledRemainderReceipt n)
      (tail : SturmChainReceipt n q (r :: cs)) : SturmChainReceipt n p (q :: r :: cs)

def SturmChainReceipt.check {n : ℕ} :
    {p : SturmPolynomialExpr n} → {cs : List (SturmPolynomialExpr n)} →
    SturmChainReceipt n p cs → Bool
  | _, _, .singleton nonzero => nonzero.enclosure.excludesZero
  | _, _, @SturmChainReceipt.terminal _ p q nonzero last =>
      nonzero.enclosure.excludesZero && sturmTerminalCheck last p q
  | _, _, @SturmChainReceipt.prepend _ p q r _ nonzero step tail =>
      nonzero.enclosure.excludesZero && sturmRemainderCheck step p q r && check tail

def SturmChainReceipt.Binds {n : ℕ} (θ : Fin n → ℝ) :
    {p : SturmPolynomialExpr n} → {cs : List (SturmPolynomialExpr n)} →
    SturmChainReceipt n p cs → Prop
  | _, _, @SturmChainReceipt.singleton _ p nonzero => nonzero.Binds θ p
  | _, _, @SturmChainReceipt.terminal _ p _ nonzero last => nonzero.Binds θ p ∧ last.Binds θ
  | _, _, @SturmChainReceipt.prepend _ p _ _ _ nonzero step tail =>
      nonzero.Binds θ p ∧ step.Binds θ ∧ Binds θ tail

theorem SturmChainReceipt.check_sound {n : ℕ} {p : SturmPolynomialExpr n}
    {cs : List (SturmPolynomialExpr n)} (R : SturmChainReceipt n p cs)
    (θ : Fin n → ℝ) (checked : R.check = true) (binding : SturmChainReceipt.Binds θ R) :
    TauCeti.Sturm.IsSignedRemainderSeq (sturmSpecialize θ p :: cs.map (sturmSpecialize θ)) := by
  induction R with
  | singleton nonzero =>
      exact TauCeti.Sturm.IsSignedRemainderSeq.singleton
        (sturm_nonzero_of_receipt checked binding)
  | terminal nonzero last =>
      simp only [SturmChainReceipt.check, Bool.and_eq_true] at checked
      exact TauCeti.Sturm.IsSignedRemainderSeq.pair
        (sturm_nonzero_of_receipt checked.1 binding.1)
        (sturmTerminalCheck_sound checked.2 binding.2)
  | prepend nonzero step tail ih =>
      simp only [SturmChainReceipt.check, Bool.and_eq_true] at checked
      exact TauCeti.Sturm.IsSignedRemainderSeq.cons
        (sturm_nonzero_of_receipt checked.1.1 binding.1)
        (sturmRemainderCheck_sound checked.1.2 binding.2.1)
        (ih checked.2 binding.2.2)

/-- Check the count and every algebraic identity for a signed chain. -/
def realSparseSturmCheck {n k : ℕ} {p : SturmPolynomialExpr n}
    {cs : List (SturmPolynomialExpr n)} (chain : SturmChainReceipt n p cs)
    (seed : SturmScaledRemainderReceipt n) (count : RealSturmCountReceipt k) : Bool :=
  chain.check && sturmSeedCheck seed p (cs.head?.getD []) &&
    decide (k = cs.length) && realSturmCountCheck count

/-- The sparse chain and exact endpoint receipts yield a distinct-root count.
Soundness uses only algebraic identities, exact scalar enclosure bindings and
the ordering of the marked endpoints. -/
theorem realSparseSturmCheck_sound {n : ℕ} {p : SturmPolynomialExpr n}
    {cs : List (SturmPolynomialExpr n)} (chain : SturmChainReceipt n p cs)
    {seed : SturmScaledRemainderReceipt n} (θ : Fin n → ℝ)
    {count : RealSturmCountReceipt (cs.map (sturmSpecialize θ)).length} {a b : ℝ}
    (checked : realSparseSturmCheck chain seed count = true) (ordered : a < b)
    (chainBinding : SturmChainReceipt.Binds θ chain) (seedBinding : seed.Binds θ)
    (left : sturmEndpointBinding (sturmSpecialize θ p :: cs.map (sturmSpecialize θ)) count.left a)
    (right : sturmEndpointBinding (sturmSpecialize θ p :: cs.map (sturmSpecialize θ)) count.right b) :
    (realRootsIn (sturmSpecialize θ p) (Ioo a b)).card = count.count := by
  simp only [realSparseSturmCheck, Bool.and_eq_true, decide_eq_true_eq] at checked
  have hseed := sturmSeedCheck_sound checked.1.1.2 seedBinding
  have headEq : sturmSpecialize θ (cs.head?.getD []) =
      ((cs.map (sturmSpecialize θ)).head?.getD 0) := by
    cases cs <;> simp [sturmSpecialize, CandidatePolynomial.eval]
  rw [headEq] at hseed
  exact realSturmCountCheck_sound checked.2 ordered
    (chain.check_sound θ checked.1.1.1 chainBinding) hseed left right



/-- One checked root in each disjoint box, together with the ambient Sturm
count, isolates every root, including even-multiplicity roots. -/
theorem realRootsIn_eq_of_singleton_counts {p : Polynomial ℝ} (hp : p ≠ 0) {s : Set ℝ}
    {n : ℕ} (box : Fin n → Set ℝ)
    (inside : ∀ i, box i ⊆ s) (disjoint : Pairwise (Disjoint on box))
    (onePerBox : ∀ i, (realRootsIn p (box i)).card = 1)
    (ambientCount : (realRootsIn p s).card = n) :
    ∃ root : Fin n → ℝ, Function.Injective root ∧
      (∀ i x, x ∈ box i ∧ p.eval x = 0 ↔ x = root i) ∧
      realRootsIn p s = Finset.univ.image root := by
  classical
  choose root hr using fun i ↦ Finset.card_eq_one.mp (onePerBox i)
  have locations (i : Fin n) (x : ℝ) : x ∈ box i ∧ p.eval x = 0 ↔ x = root i := by
    rw [← mem_realRootsIn hp, hr i, Finset.mem_singleton]
  have hi (i : Fin n) : root i ∈ box i ∧ p.eval (root i) = 0 :=
    (locations i (root i)).mpr rfl
  have hinj : Function.Injective root := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (disjoint hne) (hi i).1 (hij ▸ (hi j).1)
  refine ⟨root, hinj, locations, realRootsIn_eq_of_count hp ?_ ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨inside i (hi i).1, (hi i).2⟩
  · rw [ambientCount, Finset.card_image_of_injective _ hinj]
    simp



end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.realSturmCountCheck_sound
#print axioms CatalanCore.Uniform.Decay.CurveSign.realCanonicalSturmCountCheck_sound
#print axioms CatalanCore.Uniform.Decay.CurveSign.sturmSpecialize_derivative
#print axioms CatalanCore.Uniform.Decay.CurveSign.SturmChainReceipt.check_sound
#print axioms CatalanCore.Uniform.Decay.CurveSign.realSparseSturmCheck_sound
#print axioms CatalanCore.Uniform.Decay.CurveSign.realRootsIn_eq_of_singleton_counts
