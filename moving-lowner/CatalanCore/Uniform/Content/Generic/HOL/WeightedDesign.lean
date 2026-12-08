module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

/-!
# C7′ weighted Beta–Cauchy (C07; read-off C38)

The typed design is the data of HOL's C7′ dictionary. The raw coset fields
retain the numerator and lattice step written in the source, and the twist
singular point is the reciprocal of the integral coefficient base. The point
compiler normalizes the coset, as Python's `Fraction(c,s)` does. Its read-back
therefore returns point data, which retains the coprimality diagnostic and
identifies source presentations with the same compiled point data.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- The written C7′ weighted pairing and discrete tail. The selected-row
payload is optional in the dictionary and remains a value of the HOL schema.
-/
structure WeightedDesign where
  s : ℤ
  c : ℤ
  eps : ℤ
  w : ℤ
  e : ℤ
  h : ℚ
  d : ℚ
  aux : ℤ
  columns : ℚ
  selectedRows : Param := .none
  scale : String := "n"

/-- The data that survives compilation to the four families and the rule. -/
structure WeightedPointData where
  coset : ℚ
  eps : ℚ
  w : ℤ
  e : ℤ
  h : ℚ
  d : ℚ
  aux : ℤ
  columns : ℚ
  selectedRows : Param
  scale : String
  nonCoprime : Bool

namespace WeightedDesign

/-- A row index decoded from its written integer value. -/
def rowInt? : Param → Option ℤ
  | .int i => some i
  | .rat q => if q.den = 1 then some q.num else none
  | .str s => s.toInt?
  | _ => none

/-- The missing row set and lists of distinct nonnegative indices are
valid design data. The size and upper bound are checked at the scale. -/
def rowSetValid : Param → Bool
  | .none => true
  | .list xs =>
    match xs.mapM rowInt? with
    | some rows => decide rows.Nodup && rows.all (fun i => decide (0 ≤ i))
    | none => false
  | _ => false

/-- C7′ routing in `hol._c7_not_design` and `hol._c7_F_fails`.
Scale-dependent row-set checks are performed at finite evaluation. -/
def Covers (D : WeightedDesign) : Prop :=
  0 < D.s ∧ 1 ≤ D.w ∧ ¬ (D.c ≤ 0 ∧ D.s ∣ D.c) ∧
    (D.eps = -1 ∨ D.eps = 1) ∧ D.w ≤ D.e ∧
    D.s.natAbs.gcd D.c.natAbs = 1 ∧ D.columns ≤ D.h ∧ (D.e : ℚ) * D.h ≤ D.d ∧
    0 < D.columns ∧ 0 ≤ D.aux ∧ rowSetValid D.selectedRows = true

instance (D : WeightedDesign) : Decidable D.Covers := by
  unfold Covers
  infer_instance

def coset (D : WeightedDesign) : ℚ := (D.c : ℚ) / (D.s : ℚ)

def singularPoint (D : WeightedDesign) : Option ℚ :=
  if D.eps = 0 then none else some ((D.eps : ℚ)⁻¹)

def pointData (D : WeightedDesign) : WeightedPointData :=
  { coset := D.coset, eps := D.eps, w := D.w, e := D.e, h := D.h, d := D.d,
    aux := D.aux, columns := D.columns, selectedRows := D.selectedRows,
    scale := D.scale, nonCoprime := decide (D.s.natAbs.gcd D.c.natAbs ≠ 1) }

end WeightedDesign

namespace WeightedPointData

def alternating : CharData :=
  { modulus := 2, value := fun n => if n % 2 = 0 then 1 else -1 }

def character (D : WeightedPointData) : Option CharData :=
  if D.eps = -1 then some alternating else none

def twist (D : WeightedPointData) : Option Coef :=
  if D.eps = -1 ∨ D.eps = 1 then none else some (.rat D.eps)

def tailExtent : ℚ := 1000000

def rule (D : WeightedPointData) : LocalRule :=
  { rule := "weighted_tail"
    params := [("aux", .int D.aux), ("A", D.selectedRows)] ++
      if D.nonCoprime then [("F_fail", .list [.str "gcd(s, c) = 1"])] else [] }

/-- Four families in the compiler's order T, W, K, P. Newton factorial
normalizers are obtained from the row orders at the selected scale. -/
def compile (D : WeightedPointData) : PointForm :=
  { pairing := .cauchy, scale := D.scale, H := D.columns,
    families := [
      { segments := [⟨0, tailExtent, -D.w⟩], coset := D.coset, start := some 0,
        character := D.character, twist := D.twist },
      { segments := [⟨0, D.h, D.e⟩], coset := D.coset },
      { segments := [⟨0, D.columns, -1⟩], coset := D.coset },
      { segments := [⟨0, D.d, -1⟩], start := some 0 }],
    rules := [D.rule], freeConstants := ["L"] }

def tailEps? (T : NodeFamily) : Option ℚ :=
  match T.twist, T.character with
  | some (.rat eps), _ => some eps
  | none, some χ => if χ.value 0 = 1 then some (χ.value 1) else none
  | none, none => some 1
  | some (.sym _), _ => none

private theorem tailEps_roundtrip (D : WeightedPointData) :
    tailEps? { character := D.character, twist := D.twist } = some D.eps := by
  by_cases hm : D.eps = -1
  · simp [tailEps?, twist, character, alternating, hm]
  · by_cases hp : D.eps = 1
    · have h : (1 : ℚ) ≠ -1 := by decide
      simp [tailEps?, twist, character, hp, h]
    · simp [tailEps?, twist, character, hm, hp]

def nonCoprime? (r : LocalRule) : Bool :=
  match lookupParam r.params "F_fail" with
  | some (.list _) => true
  | _ => false

private theorem nonCoprime_roundtrip (D : WeightedPointData) :
    nonCoprime? D.rule = D.nonCoprime := by
  cases h : D.nonCoprime <;> simp [nonCoprime?, rule, h, lookupParam]

/-- Read the C7′ slots identified by the compiler's family order. The
signed orders and dimensions are retained for the paper's separate checks.
-/
def ofPointForm? (P : PointForm) : Option WeightedPointData := do
  let .cauchy := P.pairing | none
  let [T, W, K, N] := P.families | none
  let [t] := T.segments | none
  let [w] := W.segments | none
  let [k] := K.segments | none
  let [n] := N.segments | none
  let [r] := P.rules | none
  if r.rule ≠ "weighted_tail" then none else
    let .int aux ← lookupParam r.params "aux" | none
    let eps ← tailEps? T
    if t.lo = 0 ∧ t.hi = tailExtent ∧ w.lo = 0 ∧ k.lo = 0 ∧ n.lo = 0 ∧
        T.start = some 0 ∧ W.start = none ∧ K.start = none ∧ N.start = some 0 ∧
        T.coset = W.coset ∧ T.coset = K.coset ∧ N.coset = 0 ∧
        k.order = -1 ∧ n.order = -1 ∧ k.hi = P.H then
      some ⟨T.coset, eps, -t.order, w.order, w.hi, n.hi, aux, k.hi,
        (lookupParam r.params "A").getD .none, P.scale, nonCoprime? r⟩
    else none

theorem ofPointForm_compile (D : WeightedPointData) : ofPointForm? D.compile = some D := by
  have hTail :
      tailEps? {
        segments := [⟨0, tailExtent, -D.w⟩]
        coset := D.coset
        start := some 0
        character := D.character
        twist := D.twist } = some D.eps :=
    tailEps_roundtrip D
  have hRule : D.rule.rule = "weighted_tail" := rfl
  have hAux : lookupParam D.rule.params "aux" = some (.int D.aux) := rfl
  have hRows : lookupParam D.rule.params "A" = some D.selectedRows := rfl
  simp [ofPointForm?, compile, hRule, hAux, hRows, hTail, nonCoprime_roundtrip]

end WeightedPointData

/-- The C7′ point compiler. -/
def WeightedDesign.compile (D : WeightedDesign) : PointForm := D.pointData.compile

/-- The read-back is exactly the normalized compiler datum. -/
theorem WeightedDesign.ofPointForm_compile (D : WeightedDesign) :
    WeightedPointData.ofPointForm? D.compile = some D.pointData :=
  WeightedPointData.ofPointForm_compile D.pointData

end CatalanCore.Uniform.Content.Generic.HOL

