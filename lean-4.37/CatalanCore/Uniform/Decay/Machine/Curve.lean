module

public import CatalanCore.Uniform.Decay.Class.CurveSignClosedFormData
public import CatalanCore.Uniform.Decay.Machine.EP
public import CatalanCore.Uniform.Decay.Machine.Eval.CPoly

@[expose] public section

/-!# DF05 restated: the curve datum (PERIOD-SPEC §3.1-3.2, §9, §10)

The one primary datum is `CurvePoly n`: `P(z, y) = Σ_k coeff k (z; x) y^k`, degree `deg` in `y` (a field,
not a type). Everything else is generated from it: formal derivatives, the real model, the algebraic
differential `F''` as a `CurveFun`, the chart transforms. A root supplies its design only
(`DecayRootInput`); the curve form, the marking skeleton and the boxes are the type package's and the
solve's (see `Machine/Package.lean`).

Reuse (PERIOD-SPEC §5, §9.10): kept = the coordinate model types (`CurveModel` etc., used by `ReduceCert`),
the form syntax (`PolarMark`, `KinkMark`, `IntrinsicSupport`, `NormalizationRow`, period classes), the
structural checks; restated = `CurveForm`, `CurveMarking`, `IntrinsicPlace`, `PhysicalRole`,
`ContactRole`, `IntrinsicSolvedCurveData`, `DecayRootInput`; removed = `ComplexQuadratic`, `quadraticModel`,
`GermSelector`, `SelectorFunction`, `quadraticMatches` (archived in
`archive/CatalanArchive/CatalanCore/Uniform/Decay/Machine/Curve.lean.txt`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormRelation ClosedFormScalarExpr ClosedFormComplexExpr ClosedFormComplexPolynomial
   ClosedFormEndpoint ClosedFormBandKind ClosedFormDifferential ClosedFormComponent)

instance instDecEqCandidateMonomial {σ : Type} [Fintype σ] [DecidableEq σ] :
    DecidableEq (CandidateMonomial σ) := fun a b =>
  match a, b with
  | ⟨c, p⟩, ⟨d, q⟩ =>
    if h : c = d ∧ p = q then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)

/-! ## The algebraic model (kept: `ReduceCert` is stated over these) -/

abbrev CoordinatePolynomial (n arity : ℕ) := CandidatePolynomial (Fin n ⊕ Fin arity)

/-- A complex polynomial in the model's coordinates (real and imaginary parts). -/
structure CoordinateComplexPolynomial (n arity : ℕ) where
  realPart : CoordinatePolynomial n arity
  imaginaryPart : CoordinatePolynomial n arity
  deriving DecidableEq

/-- Numerator and denominator of the base coordinate as a function of the coordinates. -/
structure CoordinateRationalFunction (n arity : ℕ) where
  numerator : CoordinateComplexPolynomial n arity
  denominator : CoordinateComplexPolynomial n arity
  deriving DecidableEq

/-- A finite algebraic presentation (real coordinates; a complex coordinate occupies two entries). -/
structure CurveModel (n arity : ℕ) where
  equations : ClosedFormRelation n arity
  projection : CoordinateRationalFunction n arity
  deriving DecidableEq

/-! ## Ring operations on `ClosedFormComplexPolynomial` (D008) -/

/-- Variables of a derivative (D001). -/
inductive PVar (n : ℕ) | z | x (j : Fin n) | y

end CatalanCore.Uniform.Decay.Machine

namespace CatalanCore.Uniform.Decay.Class.CurveSign.ClosedFormComplexPolynomial

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Machine (PVar)

variable {n : ℕ}

def zero : ClosedFormComplexPolynomial n := ⟨[], []⟩

def one : ClosedFormComplexPolynomial n := ⟨CandidatePolynomial.one _, []⟩


def add (p q : ClosedFormComplexPolynomial n) : ClosedFormComplexPolynomial n :=
  ⟨p.realCoefficients ++ q.realCoefficients, p.imagCoefficients ++ q.imagCoefficients⟩

def neg (p : ClosedFormComplexPolynomial n) : ClosedFormComplexPolynomial n :=
  ⟨CandidatePolynomial.neg p.realCoefficients, CandidatePolynomial.neg p.imagCoefficients⟩

def sub (p q : ClosedFormComplexPolynomial n) : ClosedFormComplexPolynomial n := add p (neg q)


def mul (p q : ClosedFormComplexPolynomial n) : ClosedFormComplexPolynomial n :=
  ⟨CandidatePolynomial.mul p.realCoefficients q.realCoefficients ++
      CandidatePolynomial.neg (CandidatePolynomial.mul p.imagCoefficients q.imagCoefficients),
    CandidatePolynomial.mul p.realCoefficients q.imagCoefficients ++
      CandidatePolynomial.mul p.imagCoefficients q.realCoefficients⟩

/-- Rational scalar multiple. -/
def smulQ (q : ℚ) (p : ClosedFormComplexPolynomial n) : ClosedFormComplexPolynomial n :=
  ⟨p.realCoefficients.map fun t => ⟨q * t.coeff, t.powers⟩,
    p.imagCoefficients.map fun t => ⟨q * t.coeff, t.powers⟩⟩

def pow (p : ClosedFormComplexPolynomial n) : ℕ → ClosedFormComplexPolynomial n
  | 0 => one
  | k + 1 => mul (pow p k) p

/-- The derivative of a monomial in the variable `j`. -/
def dMonomial {σ : Type} [DecidableEq σ] (j : σ) (t : CandidateMonomial σ) : CandidateMonomial σ :=
  ⟨t.coeff * (t.powers j : ℚ), Function.update t.powers j (t.powers j - 1)⟩

def dPoly {σ : Type} [DecidableEq σ] (j : σ) (p : CandidatePolynomial σ) : CandidatePolynomial σ :=
  p.map (dMonomial j)

/-- Partial derivative in `z` (`none`) or in the parameter `j`; `y` does not occur (`0`). -/
def pder (v : PVar n) (p : ClosedFormComplexPolynomial n) : ClosedFormComplexPolynomial n :=
  match v with
  | .z => ⟨dPoly none p.realCoefficients, dPoly none p.imagCoefficients⟩
  | .x j => ⟨dPoly (some j) p.realCoefficients, dPoly (some j) p.imagCoefficients⟩
  | .y => zero

/-- The monomial with its `z` power dropped (its `x`-part only). -/
def monoX (t : CandidateMonomial (CandidateKept n)) : ClosedFormComplexPolynomial n :=
  ⟨[⟨t.coeff, fun i => if i = none then 0 else t.powers i⟩], []⟩

/-- `p(a(z))`: composition in the base variable (used by charts). -/

def subst (a : ClosedFormComplexPolynomial n) (p : ClosedFormComplexPolynomial n) :
    ClosedFormComplexPolynomial n :=
  let term := fun (t : CandidateMonomial (CandidateKept n)) => mul (monoX t) (pow a (t.powers none))
  let re := (p.realCoefficients.map term).foldr add zero
  let im := (p.imagCoefficients.map term).foldr add zero
  add re (mul ⟨[], CandidatePolynomial.one _⟩ im)

/-- The constant polynomial of a closed-form complex number. -/
def ofExpr (e : ClosedFormComplexExpr n) : ClosedFormComplexPolynomial n :=
  ⟨sturmAsConstant e.realPart, sturmAsConstant e.imagPart⟩

/-- The polynomial `z`. -/
def zVar : ClosedFormComplexPolynomial n := ⟨[⟨1, fun i => if i = none then 1 else 0⟩], []⟩

/-- Syntactic equality. -/
instance : DecidableEq (ClosedFormComplexPolynomial n) := fun p q =>
  if h : p.realCoefficients = q.realCoefficients ∧ p.imagCoefficients = q.imagCoefficients then
    isTrue (by cases p; cases q; simp_all)
  else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)

/-- Zero as an identity in `(z, x)`: both parts normalise to the empty list. -/
def isZero (p : ClosedFormComplexPolynomial n) : Bool :=
  (CandidatePolynomial.normalize p.realCoefficients).isEmpty &&
    (CandidatePolynomial.normalize p.imagCoefficients).isEmpty

end CatalanCore.Uniform.Decay.Class.CurveSign.ClosedFormComplexPolynomial

namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormRelation ClosedFormScalarExpr ClosedFormComplexExpr ClosedFormComplexPolynomial
   ClosedFormEndpoint ClosedFormBandKind ClosedFormDifferential ClosedFormComponent)

/-! ## The primary datum (D002-D010) -/

/-- `P(z, y) = Σ_k coeff k (z; x) · y^k`, degree `deg` in `y`. -/
structure CurvePoly (n : ℕ) where
  deg : ℕ
  coeff : Fin (deg + 1) → ClosedFormComplexPolynomial n

instance {n : ℕ} : DecidableEq (CurvePoly n) := fun P Q => by
  obtain ⟨d, c⟩ := P
  obtain ⟨d', c'⟩ := Q
  by_cases h : d = d'
  · subst h
    by_cases hc : c = c'
    · exact isTrue (by rw [hc])
    · exact isFalse (fun e => hc (by simpa using e))
  · exact isFalse (fun e => h (by cases e; rfl))

namespace CurvePoly

variable {n : ℕ}

/-- Coefficient of `y^k`, `0` above the degree. -/
def coeffAt (P : CurvePoly n) (k : ℕ) : ClosedFormComplexPolynomial n :=
  if h : k < P.deg + 1 then P.coeff ⟨k, h⟩ else ClosedFormComplexPolynomial.zero

noncomputable def eval (P : CurvePoly n) (x : Fin n → ℝ) (z y : ℂ) : ℂ :=
  ∑ k : Fin (P.deg + 1), cpolyAt (P.coeff k) x z * y ^ (k : ℕ)

/-- `P(z, ·)` as a polynomial in `y` at fixed `(x, z)`. -/
noncomputable def polyAt (P : CurvePoly n) (x : Fin n → ℝ) (z : ℂ) : Polynomial ℂ :=
  ∑ k : Fin (P.deg + 1), Polynomial.C (cpolyAt (P.coeff k) x z) * Polynomial.X ^ (k : ℕ)

/-- Leading coefficient in `y`. -/
def lead (P : CurvePoly n) : ClosedFormComplexPolynomial n := P.coeff (Fin.last P.deg)

/-- Formal derivatives of `P`, same `deg` (the `y`-derivative has top coefficient `0`). -/
def pder (P : CurvePoly n) : PVar n → CurvePoly n
  | .y => ⟨P.deg, fun k =>
      if h : k.val < P.deg then
        ClosedFormComplexPolynomial.smulQ ((k.val + 1 : ℕ) : ℚ) (P.coeff ⟨k.val + 1, by omega⟩)
      else ClosedFormComplexPolynomial.zero⟩
  | v => ⟨P.deg, fun k => ClosedFormComplexPolynomial.pder v (P.coeff k)⟩

def add (P Q : CurvePoly n) : CurvePoly n :=
  ⟨max P.deg Q.deg, fun k => ClosedFormComplexPolynomial.add (P.coeffAt k) (Q.coeffAt k)⟩

def neg (P : CurvePoly n) : CurvePoly n :=
  ⟨P.deg, fun k => ClosedFormComplexPolynomial.neg (P.coeff k)⟩

def sub (P Q : CurvePoly n) : CurvePoly n := add P (neg Q)


def mul (P Q : CurvePoly n) : CurvePoly n :=
  ⟨P.deg + Q.deg, fun k =>
    ((List.range (k.val + 1)).map fun i =>
      ClosedFormComplexPolynomial.mul (P.coeffAt i) (Q.coeffAt (k.val - i))).foldr
        ClosedFormComplexPolynomial.add ClosedFormComplexPolynomial.zero⟩

/-- Multiplication by a coefficient polynomial. -/
def smul (c : ClosedFormComplexPolynomial n) (P : CurvePoly n) : CurvePoly n :=
  ⟨P.deg, fun k => ClosedFormComplexPolynomial.mul c (P.coeff k)⟩

def pow (P : CurvePoly n) : ℕ → CurvePoly n
  | 0 => ⟨0, fun _ => ClosedFormComplexPolynomial.one⟩
  | k + 1 => mul (pow P k) P

/-- The constant polynomial. -/
def const (c : ClosedFormComplexPolynomial n) : CurvePoly n := ⟨0, fun _ => c⟩

/-- `P(z, D(z) y')`: the coefficient of `y'^j` is `coeff j · D^j`. -/
def scaleY (D : ClosedFormComplexPolynomial n) (P : CurvePoly n) : CurvePoly n :=
  ⟨P.deg, fun k => ClosedFormComplexPolynomial.mul (P.coeff k) (ClosedFormComplexPolynomial.pow D k)⟩

/-- Zero as an identity in `(z, x)` (D018): every coefficient normalises to zero. -/
def identityZero (P : CurvePoly n) : Bool :=
  (List.finRange (P.deg + 1)).all fun k => (P.coeff k).isZero

instance : Add (CurvePoly n) := ⟨add⟩
instance : Sub (CurvePoly n) := ⟨sub⟩
instance : Mul (CurvePoly n) := ⟨mul⟩

/-- Reciprocal in `y`: `coeff k ↦ coeff (deg - k)` (D101). -/
def rev (P : CurvePoly n) : CurvePoly n :=
  ⟨P.deg, fun k => P.coeff ⟨P.deg - k.val, by omega⟩⟩

/-- The y-degree, derived. -/
abbrev yDegree (P : CurvePoly n) : ℕ := P.deg

/-- Composition `Pt(base(z), N/D)` cleared of denominators: `Σ_j Pt_j(base z) N^j D^{m-j}`. -/
def compose (Pt : CurvePoly n) (base : ClosedFormComplexPolynomial n) (N D : CurvePoly n) : CurvePoly n :=
  (List.range (Pt.deg + 1)).foldr
    (fun j acc => add (smul (ClosedFormComplexPolynomial.subst base (Pt.coeffAt j))
      (mul (pow N j) (pow D (Pt.deg - j)))) acc) ⟨0, fun _ => ClosedFormComplexPolynomial.zero⟩

/-- The monomials of a coefficient, both parts. -/
def monomials (p : ClosedFormComplexPolynomial n) : List (CandidateMonomial (CandidateKept n)) :=
  p.realCoefficients ++ p.imagCoefficients

/-- `d := max (κ k + i)` over `(k, i ≤ deg_z coeff k)`, floored at `0` (D118). -/
def infDegree (P : CurvePoly n) (κ : ℤ) : ℕ :=
  (((List.finRange (P.deg + 1)).flatMap fun k =>
      (monomials (P.coeff k)).map fun t => κ * (k.val : ℤ) + (t.powers none : ℤ)).foldl max 0).toNat

/-- The chart transform at infinity: `P̃(u, v) = u^d · P(1/u, v · u^{-κ})` (D015). -/
def inf (P : CurvePoly n) (κ : ℤ) : CurvePoly n :=
  let d : ℤ := (P.infDegree κ : ℤ)
  ⟨P.deg, fun k =>
    let f := fun (t : CandidateMonomial (CandidateKept n)) =>
      (⟨t.coeff, fun i => if i = none then (d - (t.powers none : ℤ) - κ * (k.val : ℤ)).toNat
        else t.powers i⟩ : CandidateMonomial (CandidateKept n))
    ⟨(P.coeff k).realCoefficients.map f, (P.coeff k).imagCoefficients.map f⟩⟩

/-- Lowest power of the base variable among the normalised monomials of all coefficients. -/
def lowOrder (P : CurvePoly n) : ℕ :=
  let ms := (List.finRange (P.deg + 1)).flatMap fun k =>
    (CandidatePolynomial.normalize (P.coeff k).realCoefficients ++
      CandidatePolynomial.normalize (P.coeff k).imagCoefficients).map fun t => t.powers none
  ms.foldl min (ms.headD 0)

/-- Divide the exact power `τ^N` of the base variable out (`N := lowOrder` of the normalised coefficients;
the identity `τ^N Q = P` holds as an identity in `(τ, x)` by construction). -/
def divLow (P : CurvePoly n) : CurvePoly n × ℕ :=
  let N := P.lowOrder
  (⟨P.deg, fun k =>
    let f := fun (t : CandidateMonomial (CandidateKept n)) =>
      (⟨t.coeff, fun i => if i = none then t.powers i - N else t.powers i⟩ :
        CandidateMonomial (CandidateKept n))
    ⟨(CandidatePolynomial.normalize (P.coeff k).realCoefficients).map f,
      (CandidatePolynomial.normalize (P.coeff k).imagCoefficients).map f⟩⟩, N)

/-- The blow-up substitution `(z, y) = (a + κ' τ^e, y0 + τ^k w)` (D017): `Q(τ, w)` as a `CurvePoly` in
(z-slot = τ, y-slot = w), with the exact power of `τ` divided out. -/
def blowUp (P : CurvePoly n) (a κ' y0 : ClosedFormComplexExpr n) (e k : ℕ) : CurvePoly n × ℕ :=
  let zsub := ClosedFormComplexPolynomial.add (ClosedFormComplexPolynomial.ofExpr a)
    (ClosedFormComplexPolynomial.mul (ClosedFormComplexPolynomial.ofExpr κ')
      (ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar e))
  let Y : CurvePoly n := ⟨1, fun i =>
    if i.val = 0 then ClosedFormComplexPolynomial.ofExpr y0
    else ClosedFormComplexPolynomial.pow ClosedFormComplexPolynomial.zVar k⟩
  divLow ((List.range (P.deg + 1)).foldr
    (fun j acc => add (smul (ClosedFormComplexPolynomial.subst zsub (P.coeffAt j)) (pow Y j)) acc)
    ⟨0, fun _ => ClosedFormComplexPolynomial.zero⟩)

end CurvePoly

/-! ## `CurveFun` (D011-D013): a rational function of `(z, y)`, not reduced modulo `P` -/

structure CurveFun (n : ℕ) where
  num : CurvePoly n
  den : CurvePoly n

namespace CurveFun

variable {n : ℕ}

/-- Value; division by zero is Lean's `0` (every use site certifies `den ≠ 0`). -/
noncomputable def value (R : CurveFun n) (x : Fin n → ℝ) (z y : ℂ) : ℂ :=
  R.num.eval x z y / R.den.eval x z y

/-- The derivative of `R` along the surface `P = 0` in the direction `v ∈ {z, x j}`:
`D_v R = R_v - R_y P_v / P_y`, as a `CurveFun` with denominator `den² · P_y`. -/
def surfaceDeriv (P : CurvePoly n) (R : CurveFun n) (v : PVar n) : CurveFun n :=
  ⟨(R.num.pder v * R.den - R.num * R.den.pder v) * P.pder .y
     - (R.num.pder .y * R.den - R.num * R.den.pder .y) * P.pder v,
   R.den * R.den * P.pder .y⟩

/-- The chart differential: `R` after `z = 1/u`, `y = v u^κ`, including `dz = -du/u²` (D016). -/
def inf (R : CurveFun n) (κ : ℤ) : CurveFun n :=
  ⟨R.num.inf κ, R.den.inf κ⟩

end CurveFun

/-- The generated real model, coordinates `(Re z, Im z, Re y, Im y)`, projection `z`, equations
`Re P`, `Im P` (D014). The ONLY real system. -/

def CurvePoly.model {n : ℕ} (P : CurvePoly n) : CurveModel n 4 :=
  let total : CPair (Fin n ⊕ Fin 4) :=
    ((List.finRange (P.deg + 1)).map fun k =>
      CPair.mul (cpolyZ (P.coeff k)) ((yPair n).pow k.val)).foldr CPair.add ⟨[], []⟩
  { equations := [total.re, total.im]
    projection :=
      { numerator := ⟨(zPair n).re, (zPair n).im⟩
        denominator := ⟨(CPair.one : CPair (Fin n ⊕ Fin 4)).re, (CPair.one : CPair (Fin n ⊕ Fin 4)).im⟩ } }

/-! ## Reductions and quotients (D120-D122, D150-D151): type-package data, checked in the kernel -/

/-- The square-free reduced model: `P(z, D y') = D^k Pred(z, y')`, `F''(z, D y') = Fred(z, y')`. -/
structure Reduction (n : ℕ) where
  P : CurvePoly n
  D : ClosedFormComplexPolynomial n
  k : ℕ
  Pred : CurvePoly n
  Fred : CurveFun n

/-- The curve's differential before reduction is carried by the form; the check is two identities. -/

def Reduction.check {n : ℕ} (r : Reduction n) (F : CurveFun n) : Bool :=
  (r.P.scaleY r.D - CurvePoly.smul (ClosedFormComplexPolynomial.pow r.D r.k) r.Pred).identityZero &&
  ((F.num.scaleY r.D) * r.Fred.den - r.Fred.num * (F.den.scaleY r.D)).identityZero

/-- A recorded quotient `t = base(z)`, `y' = fibre(z, y)`: a computed check (D150, D151). The cofactors
`cofP`, `cofF` witness the identities modulo `P` (cross-multiplied). -/
structure Quotient (n : ℕ) where
  base : ClosedFormComplexPolynomial n
  fibreNum : CurvePoly n
  fibreDen : CurvePoly n
  Ptarget : CurvePoly n
  Ftarget : CurveFun n
  cofP : CurvePoly n
  cofF : CurvePoly n
  targetGenus : ℕ

/-- (i) `Ptarget(base z, fibre) ≡ cofP · P`, (ii) `Ftarget(base z, fibre) · base'(z) ≡ F''` cross-multiplied
modulo `P` via `cofF`, (iii) the target's genus is `0` or `1`. -/

def Quotient.check {n : ℕ} (q : Quotient n) (P : CurvePoly n) (F : CurveFun n) : Bool :=
  (q.Ptarget.compose q.base q.fibreNum q.fibreDen - q.cofP * P).identityZero &&
  (((q.Ftarget.num.compose q.base q.fibreNum q.fibreDen) *
      CurvePoly.const (ClosedFormComplexPolynomial.pder .z q.base) * F.den -
    (q.Ftarget.den.compose q.base q.fibreNum q.fibreDen) * F.num) - q.cofF * P).identityZero &&
  decide (q.targetGenus ≤ 1)

/-! ## Form (class A, generated from the design) -/

structure PolarMark (n : ℕ) where
  /-- Index into the marking's `places`. -/
  place : ℕ
  charge : Option ℚ
  residue : ClosedFormComplexExpr n

inductive Side | upper | lower

/-- A band, block or void range on the real base line with its design role and capacity. -/
structure IntrinsicSupport (n : ℕ) where
  first : ClosedFormEndpoint n
  last : ClosedFormEndpoint n
  kind : ClosedFormBandKind
  capacity : ClosedFormScalarExpr n

inductive MarkRef
  | place (index : ℕ)
  | boundary (label : ℕ)

structure Continuation where
  mark : MarkRef
  positive : Bool

inductive PeriodClass
  | relative (first last : ℕ) (continuation : List Continuation)
  | absolute (base : ℕ) (continuation : List Continuation)

structure PeriodTerm where
  pathClass : PeriodClass
  differential : ClosedFormDifferential
  component : ClosedFormComponent
  coefficient : ℚ

/-- Row `Σ coefficient · component(period) + algebraicTerm + piTerm · π + Σ c log e = 0`. -/
structure NormalizationRow (n : ℕ) where
  periodTerms : List PeriodTerm
  algebraicTerm : ClosedFormScalarExpr n
  piTerm : ℚ
  logTerms : List (ℚ × ClosedFormScalarExpr n) := []

structure KinkMark (n : ℕ) where
  place : ℕ
  jump : ClosedFormScalarExpr n

/-- The start constants: a closed form plus a rational multiple of `π` (D200). -/
structure ConstantSpec (n : ℕ) where
  expr : ClosedFormComplexExpr n
  piRe : ℚ
  piIm : ℚ

/-- A closed-form complex number at the parameter point `x` (D119). -/
noncomputable def cpt {n : ℕ} (x : Fin n → ℝ) (e : ClosedFormComplexExpr n) : ℂ :=
  ⟨sturmScalarValue x e.realPart, sturmScalarValue x e.imagPart⟩

noncomputable def ConstantSpec.value {n : ℕ} (c : ConstantSpec n) (x : Fin n → ℝ) : ℂ :=
  cpt x c.expr + (((c.piRe : ℝ) : ℂ) + ((c.piIm : ℝ) : ℂ) * Complex.I) * (Real.pi : ℂ)

/-- Generator-supplied cofactors for the principal-part identities of an end chart (D104). -/
structure PrincipalCert (n : ℕ) where
  cof : List (CurvePoly n)

/-- DF02 restated: the curve is the marked model `P(z, y) = 0`; `F'' dz` is `secondDerivative`. -/
structure CurveForm (n : ℕ) where
  poly : CurvePoly n
  polar : Array (PolarMark n)
  kinks : Array (KinkMark n)
  /-- `F''` as a rational function of `(z, y)`; never reduced modulo `P`. -/
  secondDerivative : CurveFun n
  supports : Array (IntrinsicSupport n)
  normalization : Fin n → NormalizationRow n
  derivativeConstant : ConstantSpec n := ⟨⟨[], []⟩, 0, 0⟩
  phaseConstant : ConstantSpec n := ⟨⟨[], []⟩, 0, 0⟩
  reduction : Option (Reduction n) := none
  quotient : Option (Quotient n) := none
  /-- Chart certificates by end index (OQ-12): generated from the design, checked in the kernel. -/
  principalCerts : ℕ → PrincipalCert n := fun _ => ⟨[]⟩

/-- Derived, no longer a field (D021). -/
def CurveForm.yDegree {n : ℕ} (f : CurveForm n) : ℕ := f.poly.deg

/-! ## Marking (shape rule plus the solve) -/

/-- How a marking selects a point of the curve over a base point (D022, D302, C4a). No Puiseux data, no
choice. `ordinal k a b`: the `k`-th sheet in the order of `ℓ(y) = a·Re y + b·Im y`. -/
inductive PlaceSelector (n : ℕ)
  | ordinal (k : ℕ) (a b : ℚ)
  | near (center : ClosedFormComplexExpr n)
  | exact (y0 : ClosedFormComplexExpr n) (e k : ℕ)
  | atInfinity (κ : ℤ) (v0 : ClosedFormComplexExpr n) (e k : ℕ)

/-- Semantic reading of a selector at a finite base point (D024), a `Prop`, never chosen by epsilon. -/
def PlaceSelector.IsRootAt {n : ℕ} (s : PlaceSelector n) (P : CurvePoly n) (x : Fin n → ℝ)
    (z y : ℂ) : Prop :=
  match s with
  | .ordinal k a b => P.eval x z y = 0 ∧
      {y' : ℂ | P.eval x z y' = 0 ∧ (a : ℝ) * y'.re + (b : ℝ) * y'.im < (a : ℝ) * y.re + (b : ℝ) * y.im}.ncard = k
  | .near c => P.eval x z y = 0 ∧ ∀ y', P.eval x z y' = 0 → y' ≠ y →
      dist y (cpt x c) < dist y' (cpt x c)
  | .exact y0 _ _ => P.eval x z y = 0 ∧ y = cpt x y0
  | .atInfinity .. => False

inductive BasePoint (n : ℕ) where
  | finite (value : ClosedFormComplexExpr n)
  | infinity

/-- A place: base point and selector (D023). -/
structure IntrinsicPlace (n : ℕ) where
  base : BasePoint n
  selector : PlaceSelector n

inductive Distinguished
  | head (place : ℕ)
  | branch (place : ℕ)
  | node (p q : ℕ)
  | closedProbe (p q : ℕ)
  | openProbe (support : ℕ)
  | contact (place : ℕ)

structure ContactRole where
  boundary : ℕ
  place : Option ℕ
  /-- OQ-11: which of the three level curves from a fold. -/
  arcIndex : ℕ := 0

structure PhysicalRole (n : ℕ) where
  lift : Option (PlaceSelector n)
  facing : Side
  contactPlace : Option ℕ

structure CurveMarking (n : ℕ) where
  places : Array (IntrinsicPlace n)
  distinguished : Array Distinguished
  genus : ℕ
  startPlace : ℕ
  side : Side
  orientations : Array Bool
  boundaryLabels : Array ℕ
  contacts : Array ContactRole
  physical : Array (PhysicalRole n)

structure IntrinsicSolvedCurveData (n : ℕ) where
  form : CurveForm n
  marking : CurveMarking n

/-- One rational box per independent real parameter. -/
structure CertifiedParameters (n : ℕ) where
  boxes : Fin n → RatInterval

/-- The root input: the design alone (D210). Marking, boxes and ρ are the solve's output. -/
structure DecayRootInput (Design : Type) where
  design : Design

/-- Evaluator settings: a total computable function of what the checks already compute (D202, §10.13.1).
Soundness theorems quantify over every `Settings`. -/
structure Settings where
  bits : ℕ
  bitsRoute : ℕ
  taylorTerms : ℕ
  newtonIters : ℕ
  dkIters : ℕ

def Settings.ofBits (b : ℕ) : Settings :=
  { bits := b, bitsRoute := min b 64, taylorTerms := b / 2 + 2,
    newtonIters := Nat.clog 2 (b / 2 + 2) + 1, dkIters := Nat.clog 2 b + 3 }

/-! ## Structural check -/

def CurveModel.check {n arity : ℕ} (m : CurveModel n arity) : Bool :=
  !(m.projection.denominator.realPart.isEmpty && m.projection.denominator.imaginaryPart.isEmpty)

def endpointFirstOk {n : ℕ} : ClosedFormEndpoint n → Bool
  | .positiveInfinity => false
  | _ => true

def endpointLastOk {n : ℕ} : ClosedFormEndpoint n → Bool
  | .negativeInfinity => false
  | _ => true

def IntrinsicSupport.check {n : ℕ} (s : IntrinsicSupport n) : Bool :=
  endpointFirstOk s.first && endpointLastOk s.last

def MarkRef.check (placeCount boundaryCount : ℕ) : MarkRef → Bool
  | .place i => decide (i < placeCount)
  | .boundary l => decide (l < boundaryCount)

def Continuation.check (placeCount boundaryCount : ℕ) (c : Continuation) : Bool :=
  c.mark.check placeCount boundaryCount

def PeriodClass.check (placeCount boundaryCount : ℕ) : PeriodClass → Bool
  | .relative a b cs => decide (a < placeCount ∧ b < placeCount) &&
      cs.all (Continuation.check placeCount boundaryCount)
  | .absolute a cs => decide (a < placeCount) && cs.all (Continuation.check placeCount boundaryCount)

/-- `deg ≥ 1` and `lead` formally nonzero (some monomial present) (D025). -/
def CurvePoly.check {n : ℕ} (P : CurvePoly n) : Bool :=
  decide (1 ≤ P.deg) && !((CandidatePolynomial.normalize P.lead.realCoefficients).isEmpty &&
    (CandidatePolynomial.normalize P.lead.imagCoefficients).isEmpty)

/-- `den` formally nonzero. -/
def CurveFun.check {n : ℕ} (R : CurveFun n) : Bool :=
  (List.finRange (R.den.deg + 1)).any fun k => !(R.den.coeff k).isZero

/-- Reduction identities, when a reduction is stored. -/
def CurveForm.reductionOk {n : ℕ} (f : CurveForm n) : Bool :=
  match f.reduction with
  | none => true
  | some r => r.check f.secondDerivative

def CurveForm.check {n : ℕ} (f : CurveForm n) : Bool :=
  f.poly.check && f.secondDerivative.check && f.reductionOk && f.supports.all IntrinsicSupport.check

/-- Equality of base points as syntax. -/
def BasePoint.sameAs {n : ℕ} : BasePoint n → BasePoint n → Bool
  | .infinity, .infinity => true
  | .finite a, .finite b =>
    decide (a.realPart = b.realPart) && decide (a.imagPart = b.imagPart)
  | _, _ => false

/-- Equality of selectors as syntax. -/
def PlaceSelector.sameAs {n : ℕ} : PlaceSelector n → PlaceSelector n → Bool
  | .ordinal k a b, .ordinal k' a' b' => decide (k = k') && decide (a = a') && decide (b = b')
  | .near a, .near b => decide (a.realPart = b.realPart) && decide (a.imagPart = b.imagPart)
  | .exact a e k, .exact b e' k' => decide (a.realPart = b.realPart) && decide (a.imagPart = b.imagPart) &&
      decide (e = e') && decide (k = k')
  | .atInfinity κ a e k, .atInfinity κ' b e' k' => decide (κ = κ') && decide (a.realPart = b.realPart) &&
      decide (a.imagPart = b.imagPart) && decide (e = e') && decide (k = k')
  | _, _ => false

/-- Two places over one base point with distinct selectors. -/
def twoPlacesOverOnePoint {n : ℕ} (places : Array (IntrinsicPlace n)) (p q : ℕ) : Bool :=
  match places[p]?, places[q]? with
  | some a, some b => a.base.sameAs b.base && !a.selector.sameAs b.selector
  | _, _ => false

/-- Selector coherence (D026): `atInfinity` iff the base is infinite; weights `e ≥ 1`. -/
def PlaceSelector.coherent {n : ℕ} (base : BasePoint n) : PlaceSelector n → Bool
  | .atInfinity _ _ e _ => (match base with | .infinity => true | _ => false) && decide (1 ≤ e)
  | .exact _ e _ => (match base with | .finite _ => true | _ => false) && decide (1 ≤ e)
  | _ => (match base with | .finite _ => true | _ => false)

def IntrinsicPlace.check {n : ℕ} (p : IntrinsicPlace n) : Bool := p.selector.coherent p.base

def Distinguished.check {n : ℕ} (places : Array (IntrinsicPlace n)) (supportCount : ℕ) :
    Distinguished → Bool
  | .head p | .branch p | .contact p => decide (p < places.size)
  | .node p q | .closedProbe p q => twoPlacesOverOnePoint places p q
  | .openProbe s => decide (s < supportCount)

def CurveMarking.check {n : ℕ} (k : CurveMarking n) (supportCount : ℕ) : Bool :=
  decide (k.startPlace < k.places.size ∧ k.orientations.size = supportCount) &&
  k.places.all IntrinsicPlace.check &&
  k.boundaryLabels.all (fun s => decide (s < supportCount)) &&
  k.distinguished.all (Distinguished.check k.places supportCount) &&
  k.contacts.all (fun c =>
    decide (c.boundary < k.boundaryLabels.size) && c.place.all fun p => decide (p < k.places.size)) &&
  k.physical.all (fun r => r.contactPlace.all fun p => decide (p < k.places.size))

/-- The old `startRegular`, structural, under its new name (D027): the start base is that of no log place
and no kink. -/
def IntrinsicSolvedCurveData.startAwayFromLogs {n : ℕ} (c : IntrinsicSolvedCurveData n) : Bool :=
  match c.marking.places[c.marking.startPlace]? with
  | none => false
  | some s =>
    (c.form.polar.all fun p => match c.marking.places[p.place]? with
      | some q => !s.base.sameAs q.base
      | none => true) &&
    (c.form.kinks.all fun p => match c.marking.places[p.place]? with
      | some q => !s.base.sameAs q.base
      | none => true)

/-- Structural only (D027): indices in range, supports ordered by role, period classes name existing marks.
OQ-1 alternative A: the start place may be an integrable end, so `startAwayFromLogs` is part of the
regular-start branch of `startOK` (`Eval/Poly`), not of this check. -/
def IntrinsicSolvedCurveData.check {n : ℕ} (c : IntrinsicSolvedCurveData n) : Bool :=
  c.form.check && c.marking.check c.form.supports.size &&
  c.form.polar.all (fun p => decide (p.place < c.marking.places.size)) &&
  c.form.kinks.all (fun p => decide (p.place < c.marking.places.size)) &&
  decide (∀ i, ((c.form.normalization i).periodTerms.all fun t =>
    t.pathClass.check c.marking.places.size c.marking.boundaryLabels.size) = true)

def CertifiedParameters.check {n : ℕ} (p : CertifiedParameters n) : Bool :=
  decide (∀ i, (p.boxes i).valid = true)

/-! ## Denotations -/

/-- The model's equations hold at parameters `x` and real coordinates `y` (kept: `ReduceCert` is stated
over it). -/
def CurveModel.Holds {n arity : ℕ} (m : CurveModel n arity) (x : Fin n → ℝ)
    (y : Fin arity → ℝ) : Prop :=
  ∀ e ∈ m.equations, CandidatePolynomial.eval (Rat.castHom ℝ) (Sum.elim x y) e = 0

/-- `x` lies in the boxes. -/
def CertifiedParameters.Mem {n : ℕ} (p : CertifiedParameters n) (x : Fin n → ℝ) : Prop :=
  ∀ i, (p.boxes i).Contains (x i)

/-- The exact defining equations (normalization rows with no period term) vanish at `x`. -/
def IntrinsicSolvedCurveData.AlgebraicHolds {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) : Prop :=
  ∀ i, (c.form.normalization i).periodTerms = [] →
    sturmScalarValue x (c.form.normalization i).algebraicTerm +
      ((c.form.normalization i).piTerm : ℝ) * Real.pi = 0

def EndpointLE {n : ℕ} (x : Fin n → ℝ) : ClosedFormEndpoint n → ClosedFormEndpoint n → Prop
  | .negativeInfinity, _ => True
  | _, .positiveInfinity => True
  | .finite a, .finite b => sturmScalarValue x a ≤ sturmScalarValue x b
  | _, _ => False

def IntrinsicSolvedCurveData.SupportsOrdered {n : ℕ} (c : IntrinsicSolvedCurveData n)
    (x : Fin n → ℝ) : Prop :=
  ∀ s ∈ c.form.supports, EndpointLE x s.first s.last

end CatalanCore.Uniform.Decay.Machine
