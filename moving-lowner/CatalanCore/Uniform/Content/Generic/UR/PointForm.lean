module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# The point form of a content functional (schema (S1)-(S9))

Formal counterpart of `N9-CONTENT-UNIVERSAL-SCHEMA-2026-11-24` §1 and of the data type built by
`readoff/universal/{schema,compile,hol}.py`.  A content functional is a finite sum of local
Laurent forms at points; a `PointForm` lists the points with their local data and nothing else.
Every root's HOL description is a *value* of `PointForm` (`Values` section below).

* (S1) local Laurent form: carried by `Segment.order` (order `o`, zero if `o > 0`, pole if `o < 0`),
  the jet order `NodeFamily.J` (number of Taylor coefficients read) and the coefficient data;
* (S2) `NodeFamily`: order profile on segments, or `(kind, order)` per coset (`cosetProfile`),
  jet order, twist `z` and/or character `χ` (coefficients on cosets), reflection, start `A₀`,
  offset `c'`, centre order;
* (S3) `InfPoint`: polar `r_∞(x) = (a + b x)₊` slots at a rung, or finite-disc block `(rank, offset)`;
* (S4) `EndPoint`: Gamma points, factorial products, lemma denominators, admissible cone, two-variable
  Euler fibres (`GammaData`), moment endpoints (`MomentData`), or a data endpoint (`EndPoint.data`):
  named fields, as in HOL's `EndPoint(data)` (the Beta–Cauchy point data, for example);
* (S5) `NormPoint`: `fact`, `basis`, `basisEndpoint`;
* (S6) `LocalRule`: a closed rule id with `Param` payload (rows whose local datum is not a function
  of orders alone), plus `ResidueBlock` and `CollisionClasses` (HOL path/pencil data);
* (S7) coefficient data: `Coef` (rational or symbolic twist value), `PointForm.z0`, free constants;
* (S8) `Representation`;
* (S9) `PointForm`, with its pairing and the design input `provenance`.

Everything is exact (`ℚ`).  Positions are in units of the scale `n` (`y = j/n`).

**The type mirrors HOL's point-form schema field for field.** Where HOL's fields are open (a string
tag, a dictionary of named values), the Lean type is open too:
* `Pairing.named` holds every pairing name besides the five with their own constructors;
* `EndPoint.data` holds an endpoint as named fields;
* `Param` covers every value a field takes (integer, rational, string, boolean, none, list, dictionary).

So every point form HOL compiles is a value of `PointForm`, and a new HOL kind needs no change here.
Its typed design and decoder go in `HOL/*` (for example `HOL/BetaScheme`).  The tags the reader
dispatches on with a fixed meaning (`NormKind`, `InfPoint`, `CosetKind`) list every kind HOL emits.
HOL's text labels (the name, `compiled_from`, the derivation) and its optional decay payload are not
part of the type: the content reader never reads them.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

/-! ### Coefficients and payloads -/

/-- (S7) a coefficient value: a rational, or a symbolic free constant. -/
inductive Coef
  | rat (q : ℚ)
  | sym (name : String)

/-- The numeric value of a coefficient, when it is a rational. -/
def Coef.val? : Coef → Option ℚ
  | .rat q => some q
  | .sym _ => none

/-- A named value of a local rule (S6), a data endpoint (S4) or the design input: every shape a HOL
field takes (integer, rational, string, boolean, none, list, dictionary of named values). -/
inductive Param
  | int (v : ℤ)
  | rat (v : ℚ)
  | str (s : String)
  | bool (b : Bool)
  | list (l : List Param)
  | none
  | dict (fields : List (String × Param))

/-- An affine expression `const + Σ coeff · param` in named parameters (the scale `n` and the
design parameters). -/
structure AffExpr where
  lin : List (String × ℚ) := []
  const : ℚ := 0

/-- The affine expression `d·n + o`. -/
def AffExpr.inN (d o : ℚ) : AffExpr := { lin := [("n", d)], const := o }

/-! ### (S2) node families -/

/-- Order `order` on the range `lo < y ≤ hi` (`order > 0`: zeros of that order, `order < 0`: poles). -/
structure Segment where
  lo : ℚ
  hi : ℚ
  order : ℤ

/-- Kind of a coset in a multicoset profile. -/
inductive CosetKind
  | zero
  | pole
  | none

/-- `(kind, order)` of one coset `j mod q`. -/
structure CosetOrder where
  kind : CosetKind
  order : ℕ

/-- A character twist: the coefficient of the point `j` is `value (j mod modulus)`.  The modulus is positive
(HOL's characters are periodic coefficient sequences; a modulus `0` would be an arbitrary coefficient sequence,
outside HOL's parameter space). -/
structure CharData where
  modulus : ℕ
  value : ℕ → ℚ
  pos : 0 < modulus := by decide

/-- (S2) A family of points `β + j/q`.  The order profile is given on segments, or by a
`(kind, order)` per coset `j mod q` (`cosetProfile`, a multicoset family on `(1/q)ℤ` of span `span`). -/
structure NodeFamily where
  segments : List Segment := []
  /-- jet order: number of Taylor coefficients read at a node (the level is `e - J`) -/
  J : ℕ := 0
  /-- reflection `y ↔ -y` (spine `t = -y²`); classes are `±β` pairs -/
  reflection : Bool := false
  /-- the points lie on `(1/q)ℤ` (multipole families) -/
  latticeQ : ℕ := 1
  cosetProfile : Option (List CosetOrder) := none
  /-- first-period offset `c'` (pole coset relative to the start) -/
  coset : ℚ := 0
  /-- summation start `A₀` (classes beyond `A₀ +` last pole are dead) -/
  start : Option ℚ := none
  /-- class rank is the number of pole slots (F1 A5) -/
  truncateAtDim : Bool := false
  /-- twist: the coefficient of the point `j` is `z^j` -/
  twist : Option Coef := none
  /-- character: the coefficient of the point `j` is `χ (j mod q)` -/
  character : Option CharData := none
  /-- net order at `y = 0` of a reflected family (ramified centre) -/
  centerOrder : Option ℤ := none
  /-- node range `|j| ≤ span · n` (multipole) -/
  span : Option ℚ := none

/-! ### (S3) the point ∞ -/

/-- (S3) the point `∞`: polar `r_∞(x) = (a + b x)₊` slots at the given rung, or a finite-disc block
`(rank, offset)` per class. -/
inductive InfPoint
  | polar (a b : ℚ) (rung : ℤ)
  | disc (rank offset : ℤ)

/-! ### (S4) endpoints and Gamma points -/

inductive GammaSide
  | num
  | den

/-- A Gamma point (position affine in the parameters) with its multiplicity. -/
structure GammaPoint where
  pos : AffExpr
  mult : ℕ
  side : GammaSide

/-- `(ℓ)!^power` with `ℓ` affine (factorial products `N_form`, `N_inv`, lemma denominators). -/
structure FactorialTerm where
  arg : AffExpr
  power : ℤ

/-- The four marked points of the inner line of a two-variable Euler fibre. -/
inductive MarkedAt
  | zero
  | one
  | movingRoot
  | infty

structure MarkedPoint where
  at_ : MarkedAt
  exponent : AffExpr

/-- (C8') one fibration of a two-variable Euler integral: marked points with exponents, the Gamma
points of the fibre summand, and the two linear forms `L0 + v L1` as `(u-degree, z-power, coefficient)`
triples. -/
structure Euler2Fibre where
  points : List MarkedPoint
  gammaNum : List AffExpr
  gammaDen : List AffExpr
  L0 : List (ℕ × ℤ × ℚ)
  L1 : List (ℕ × ℤ × ℚ)

/-- (S4) for a single linear form: the summand `Σ_t (1/r!)(-d/dt)^r ∏ Γ(t + A_j)/Γ(t + B_j)`. -/
structure GammaData where
  gammas : List GammaPoint
  order : ℕ := 0
  start : AffExpr := {}
  nForm : List FactorialTerm := []
  nInv : List FactorialTerm := []
  lemmaDen : List FactorialTerm := []
  /-- admissible cone: every listed affine form is `≥ 0` -/
  admissible : List AffExpr := []
  twist : Option Coef := none
  euler2 : List Euler2Fibre := []

/-- (S4) for a moment functional: weight `x^t0` on `[e0, e1]`, Laurent polynomial `z`. -/
structure MomentData where
  e0 : ℚ
  e1 : ℚ
  t0 : ℤ
  /-- the Laurent polynomial `z(x) = Σ c x^e`, as `(e, c)` -/
  laurent : List (ℤ × ℚ)

/-- (S4) an endpoint: Gamma data, moment data, or named fields (HOL's `EndPoint(data)`). -/
inductive EndPoint
  | gamma (d : GammaData)
  | moment (d : MomentData)
  | data (fields : List (String × Param))

/-! ### (S5) normaliser points -/

inductive NormKind
  | fact
  | basis
  | basisEndpoint

/-- (S5) `fact`: `c·n·v_p((N n)!)`; `basis`: `c·Σ_{i<h} v_p((N i)!)`; `basisEndpoint` likewise at the
endpoints. -/
structure NormPoint where
  kind : NormKind
  N : ℚ
  c : ℚ

/-! ### (S6) local rules and HOL path data -/

/-- (S6) a local rung datum not determined by orders alone: a closed rule id with its parameters. -/
structure LocalRule where
  rule : String
  params : List (String × Param) := []

/-- Signed order on an inclusive index range with endpoints affine in `n`: `a n + b`. -/
structure ResidueBlock where
  lower : ℤ × ℤ
  upper : ℤ × ℤ
  order : ℤ

/-- A label of a collision edge (an integer or a name). -/
inductive Label
  | int (v : ℤ)
  | name (s : String)

structure CollisionComponent where
  edges : List (Label × Label × ℤ)
  multiplicity : ℚ × ℚ := (1, 0)

structure CollisionBand where
  lo : ℚ
  hi : ℚ
  background : ℤ
  components : List CollisionComponent

/-- Exact evaluation labels, or a path schedule with a fixed index stride. -/
structure CollisionClasses where
  kind : String
  pathStride : ℕ := 0
  bands : List CollisionBand := []
  outsideLower : Option ℚ := none

/-! ### (S9) the point form -/

/-- The pairing names with their own constructors. -/
def Pairing.builtinNames : List String := ["hankel", "cauchy", "linear", "moment", "pade"]

/-- (S9) the pairing of a point form.  HOL's pairing is a name; `named` holds every name besides the
five with their own constructors, so the name determines the pairing (`Pairing.ofName_name`). -/
inductive Pairing
  | hankel
  | cauchy
  | linear
  | moment
  | pade
  | named (name : String) (fresh : name ∉ Pairing.builtinNames := by decide)

/-- The name of a pairing, as HOL writes it. -/
def Pairing.name : Pairing → String
  | .hankel => "hankel"
  | .cauchy => "cauchy"
  | .linear => "linear"
  | .moment => "moment"
  | .pade => "pade"
  | .named s _ => s

/-- The pairing with a given name. -/
def Pairing.ofName (s : String) : Pairing :=
  if h1 : s = "hankel" then .hankel else if h2 : s = "cauchy" then .cauchy
  else if h3 : s = "linear" then .linear else if h4 : s = "moment" then .moment
  else if h5 : s = "pade" then .pade
  else .named s (by simp [Pairing.builtinNames, h1, h2, h3, h4, h5])

/-- The name determines the pairing. -/
theorem Pairing.ofName_name (p : Pairing) : Pairing.ofName p.name = p := by
  cases p with
  | named s h =>
    simp only [Pairing.builtinNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp [Pairing.ofName, Pairing.name, h1, h2, h3, h4, h5]
  | _ => rfl

/-- (S9) the point form of a construction. -/
structure PointForm where
  pairing : Pairing
  scale : String := "n"
  H : ℚ := 1
  families : List NodeFamily := []
  inf : List InfPoint := []
  endpoints : List EndPoint := []
  norm : List NormPoint := []
  rules : List LocalRule := []
  /-- (S7) the twist value `z₀` -/
  z0 : Option Coef := none
  freeConstants : List String := []
  residueBlocks : List ResidueBlock := []
  collision : Option CollisionClasses := none
  /-- the design input, as named values (HOL's `provenance`; the delegated local rules read it) -/
  provenance : List (String × Param) := []

/-- The point kinds present (the local signature the reader dispatches on, never a family name). -/
inductive PointKind
  | nodes (multicoset reflected twisted character started : Bool)
  | inf (polar : Bool)
  | gamma
  | moment
  | endpoint (keys : List String)
  | rule (id : String)
  | collision (kind : String)

def NodeFamily.kind (F : NodeFamily) : PointKind :=
  .nodes F.cosetProfile.isSome F.reflection F.twist.isSome F.character.isSome F.start.isSome

def InfPoint.kind : InfPoint → PointKind
  | .polar .. => .inf true
  | .disc .. => .inf false

def EndPoint.kind : EndPoint → PointKind
  | .gamma _ => .gamma
  | .moment _ => .moment
  | .data fs => .endpoint (fs.map Prod.fst)

/-- The local signature of a point form: its pairing and the list of point kinds. -/
def PointForm.signature (P : PointForm) : Pairing × List PointKind :=
  (P.pairing,
    P.families.map NodeFamily.kind ++ P.inf.map InfPoint.kind ++ P.endpoints.map EndPoint.kind ++
      P.rules.map (fun r => PointKind.rule r.rule) ++
      (P.collision.map (fun c => PointKind.collision c.kind)).toList)

/-! ### (S8) representations -/

/-- The three kinds of representation of §6: (a) group/orbit moves generated by the Gamma points,
(b) rearrangements of sums, (c) sub-quantities (maximum of proved lower bounds). -/
inductive RepKind
  | orbit
  | rearrangement
  | subquantity

/-- (S8) a representation of `P`: an image point form `P'` and the scalar `r_g` (as a function of the
scale `n`) with `Q = r_g · Q_g` coefficientwise; the equation is a statement of the semantic layer. -/
structure Representation (P : PointForm) where
  kind : RepKind
  image : PointForm
  scalar : ℕ → ℚ

/-! ### Order profile of a node family -/

namespace NodeFamily

/-- Sum of the zero orders of the segments covering `y`. -/
def zprof (F : NodeFamily) (y : ℚ) : ℤ :=
  (F.segments.map (fun s => if (s.lo < y ∧ y ≤ s.hi) ∧ 0 < s.order then s.order else 0)).sum

/-- Sum of the pole orders (as positive numbers) of the segments covering `y`. -/
def pprof (F : NodeFamily) (y : ℚ) : ℤ :=
  (F.segments.map (fun s => if (s.lo < y ∧ y ≤ s.hi) ∧ s.order < 0 then -s.order else 0)).sum

/-- Net order of the profile at `y` (`o > 0` zeros, `o < 0` poles). -/
def profile (F : NodeFamily) (y : ℚ) : ℤ := F.zprof y - F.pprof y

/-- The points of the family: the union of the segments. -/
def support (F : NodeFamily) : Set ℚ := {y | ∃ s ∈ F.segments, s.lo < y ∧ y ≤ s.hi}

/-- The union of the pole segments. -/
def poleSupport (F : NodeFamily) : Set ℚ :=
  {y | ∃ s ∈ F.segments, s.order < 0 ∧ s.lo < y ∧ y ≤ s.hi}

/-- The order thresholds: segment ends and the start `A₀`. -/
def thresholdSet (F : NodeFamily) : Finset ℚ :=
  (F.segments.flatMap (fun s => [s.lo, s.hi])).toFinset ∪ F.start.toList.toFinset

lemma lo_mem_thresholdSet (F : NodeFamily) {s : Segment} (hs : s ∈ F.segments) :
    s.lo ∈ F.thresholdSet := by
  unfold thresholdSet
  refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s, hs, ?_⟩))
  simp

lemma hi_mem_thresholdSet (F : NodeFamily) {s : Segment} (hs : s ∈ F.segments) :
    s.hi ∈ F.thresholdSet := by
  unfold thresholdSet
  refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s, hs, ?_⟩))
  simp

/-- A segment covers `y` iff it covers `b`, for `y` in a window `(a, b]` without interior threshold. -/
lemma covers_iff_of_window (F : NodeFamily) {a b y : ℚ} (hy1 : a < y) (hy2 : y ≤ b)
    (hno : ∀ t ∈ F.thresholdSet, ¬ (a < t ∧ t < b)) {s : Segment} (hs : s ∈ F.segments) :
    (s.lo < y ∧ y ≤ s.hi) ↔ (s.lo < b ∧ b ≤ s.hi) := by
  have hlo := hno _ (F.lo_mem_thresholdSet hs)
  have hhi := hno _ (F.hi_mem_thresholdSet hs)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨lt_of_lt_of_le h1 hy2, ?_⟩
    by_contra h
    push_neg at h
    exact hhi ⟨lt_of_lt_of_le hy1 h2, h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, le_trans hy2 h2⟩
    by_contra h
    push_neg at h
    exact hlo ⟨lt_of_lt_of_le hy1 h, h1⟩

/-- The zero and pole profiles are constant on a window `(a, b]` without interior threshold. -/
lemma zprof_pprof_const_on_window (F : NodeFamily) {a b y : ℚ} (hy1 : a < y) (hy2 : y ≤ b)
    (hno : ∀ t ∈ F.thresholdSet, ¬ (a < t ∧ t < b)) :
    F.zprof y = F.zprof b ∧ F.pprof y = F.pprof b := by
  have key : ∀ s ∈ F.segments, (s.lo < y ∧ y ≤ s.hi) ↔ (s.lo < b ∧ b ≤ s.hi) :=
    fun s hs => F.covers_iff_of_window hy1 hy2 hno hs
  constructor
  · unfold zprof
    congr 1
    apply List.map_congr_left
    intro s hs
    simp only [key s hs]
  · unfold pprof
    congr 1
    apply List.map_congr_left
    intro s hs
    simp only [key s hs]

lemma profile_const_on_window (F : NodeFamily) {a b y : ℚ} (hy1 : a < y) (hy2 : y ≤ b)
    (hno : ∀ t ∈ F.thresholdSet, ¬ (a < t ∧ t < b)) : F.profile y = F.profile b := by
  obtain ⟨h1, h2⟩ := F.zprof_pprof_const_on_window hy1 hy2 hno
  unfold profile; rw [h1, h2]

end NodeFamily

/-! ### Values: the roots' descriptions as `PointForm`s

These definitions show the type is general enough; they are the shapes of the compilation lemmas
C1-C9 of the schema note (§2) and of the instance table (§5). -/

section Values

/-- C1: a rational summand `Σ z^k (D^J (g R))(k)`: one node family, with twist, start, reflection. -/
def rationalSummand (segs : List Segment) (J : ℕ) (z : Option Coef) (start : Option ℚ)
    (reflection : Bool) (c' : ℚ) (H : ℚ) (norm : List NormPoint) : PointForm :=
  { pairing := .hankel, H := H, norm := norm
    families := [{ segments := segs, J := J, twist := z, start := start, reflection := reflection,
                   coset := c' }] }

/-- C2: umbral kernel `D_N^r / D_K` (zeros of order `r-1` on `(0, kN]`, simple poles on `(kN, kK]`,
reflected), polar point `∞` with `r_∞(x) = ((r-1) kN + H - J x / 2)₊` at rung `-1`, normaliser points. -/
def umbralKernel (r : ℕ) (kN kK : ℚ) (J : ℕ) (H : ℚ) (norm : List NormPoint) : PointForm :=
  { pairing := .hankel, H := H, norm := norm
    families := [{ segments := [⟨0, kN, (r : ℤ) - 1⟩, ⟨kN, kK, -1⟩], J := J, reflection := true }]
    inf := [.polar (((r : ℚ) - 1) * kN + H) (-(J : ℚ) / 2) (-1)] }

/-- C4: a jet operator: one node family with possibly negative positions (orders `o_f` on `(lo_f, hi_f]`),
jet order `J*`, factorial normaliser points and the finite-`n` end offsets as a rule datum. -/
def jetOperator (segs : List Segment) (Jstar : ℕ) (H : ℚ) (norm : List NormPoint)
    (offsets : List (ℤ × ℤ)) : PointForm :=
  { pairing := .hankel, H := H, norm := norm
    families := [{ segments := segs, J := Jstar }]
    rules := [{ rule := "jet",
                params := [("end_offsets",
                  .list (offsets.map fun p => .list [.int p.1, .int p.2]))] }] }

/-- C3: a multipole sum on `(1/q)ℤ`: one reflected multicoset family with span `W`, block size `H = C`. -/
def multipoleSum (q : ℕ) (cosets : List CosetOrder) (W C : ℚ) (kappa : List NormPoint) : PointForm :=
  { pairing := .hankel, H := C, norm := kappa
    families := [{ reflection := true, latticeQ := q, cosetProfile := some cosets, span := some W }] }

/-- C5: a Cauchy/Löwner frame `Σ_j c_j (z + a_j/q_j)^{-m_j}`: one pole family per term on the coset
`a_j/q_j`, order `-m_j`, coefficient `c_j`, plus the frame geometry as a rule. -/
def cauchyFrame (terms : List (ℚ × ℕ × ℚ)) (geometry : List (String × Param)) : PointForm :=
  { pairing := .cauchy
    families := terms.map fun t =>
      { segments := [⟨0, 1000000, -(t.2.1 : ℤ)⟩], coset := t.1,
        character := some { modulus := 1, value := fun _ => t.2.2 } }
    rules := [{ rule := "loewner_cell", params := geometry }] }

/-- C8: a factorial-ratio summand / Euler integral. -/
def gammaSummand (d : GammaData) : PointForm :=
  { pairing := .linear, endpoints := [.gamma d] }

/-- C9: a moment functional `∫_{e0}^{e1} x^{t0} z(x)^k dx`. -/
def momentFunctional (d : MomentData) : PointForm :=
  { pairing := .moment, endpoints := [.moment d] }

/-- CT: a character tail `Σ_{n > N k} χ(n)/n^s`: one started pole family of order `s` on `(1/N)ℤ` with
coset coefficients `χ`. -/
def characterTail (N : ℕ) (s : ℕ) (χ : CharData) (start : ℚ) : PointForm :=
  { pairing := .hankel
    families := [{ segments := [⟨0, 1000000, -(s : ℤ)⟩], latticeQ := N, start := some start,
                   character := some χ }] }

end Values

end CatalanCore.Uniform.Content.Generic.UR
