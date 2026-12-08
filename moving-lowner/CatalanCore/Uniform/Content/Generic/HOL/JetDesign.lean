module

public import CatalanCore.Uniform.Content.Generic.UR.PointForm
public import CatalanCore.Uniform.Content.Generic.UR.MatSize
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-! # Typed C4′ input to the signed jet row

The native compiler emits one unreflected node family and retains the finite endpoint
offsets in its local rule. Operator and free coefficients belong to the actual functional.
Only the top jet enters the point-form rate computation.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- A signed run with optional exact offsets for its open-left interval `(lo n + a, hi n + b]`.
An implicit run uses the floors of the two nominal ends. -/
structure JetRun where
  segment : Segment
  offsets : Option (ℤ × ℤ) := none

/-- Rational-function coefficients of the native jet functional. The natural indices name the
algebraically independent free variables of the Gauss valuation. -/
abbrev JetCoefficientField := FractionRing (MvPolynomial ℕ ℚ)

/-- The C4′ factor profile, coefficient data and normalisation. The harmonic window in the native
point form is one-sided and starts at 1. The source origin and twist record the rule's gain bit. -/
structure JetDesign where
  runs : List JetRun
  H : ℚ
  jets : List ℕ
  weights : List (ℕ × JetCoefficientField) := []
  free : List (ℕ × JetCoefficientField) := []
  factorials : List (ℚ × ℚ) := []
  basis : List (ℚ × ℚ) := []
  scale : String := "n"
  declaredStride : ℕ := 1
  origin : ℤ := 0
  z : ℚ := 1

/-- The left end of the open-left integer interval. Exact slopes are integral on the stride. -/
def JetRun.leftAt (run : JetRun) (n : ℕ) : ℤ :=
  ⌊run.segment.lo * n⌋ + (run.offsets.map Prod.fst).getD 0

/-- The right end of the open-left integer interval. -/
def JetRun.rightAt (run : JetRun) (n : ℕ) : ℤ :=
  ⌊run.segment.hi * n⌋ + (run.offsets.map Prod.snd).getD 0

/-- The largest derivative read by the native C4′ observation. -/
def JetDesign.J (D : JetDesign) : ℕ :=
  D.jets.foldl max 0

/-- The fixed design stride clears the rank and all exact run endpoint denominators. -/
def JetDesign.stride (D : JetDesign) : ℕ :=
  D.runs.foldl (fun q r => match r.offsets with
    | none => q
    | some _ => Nat.lcm (Nat.lcm q r.segment.lo.den) r.segment.hi.den)
    (Nat.lcm D.H.den (max 1 D.declaredStride))

/-- The actual scale at progression index `n`. -/
def JetDesign.scaleAt (D : JetDesign) (n : ℕ) : ℕ :=
  D.stride * n

/-- Scalar powers apply to the full determinant at a legal scale.
Each basis power is applied directly to its product of factorials. -/
def JetDesign.IntegralNormaliser (D : JetDesign) : Prop :=
  (∀ a ∈ D.factorials, ((a.2 * D.H) * (D.stride : ℚ)).den = 1) ∧
    (∀ a ∈ D.basis, a.2.den = 1)

/-- The C4′ input domain. Rate availability is tested by the optional bulk read. -/
def JetDesign.Covers (D : JetDesign) : Prop :=
  0 < D.H ∧ D.jets.length ≠ 0 ∧
    (∀ r ∈ D.runs, r.segment.lo ≤ r.segment.hi) ∧
    (∀ a ∈ D.factorials, 0 ≤ a.1) ∧
    (∀ a ∈ D.basis, 0 < a.1) ∧
    0 < D.declaredStride ∧ D.IntegralNormaliser

theorem JetDesign.Covers.basis_pos {D : JetDesign} (hD : D.Covers) {a : ℚ × ℚ}
    (ha : a ∈ D.basis) : 0 < a.1 :=
  hD.2.2.2.2.1 a ha

theorem JetDesign.Covers.integralNormaliser {D : JetDesign} (hD : D.Covers) :
    D.IntegralNormaliser :=
  hD.2.2.2.2.2.2

instance JetDesign.instDecidableCovers (D : JetDesign) : Decidable D.Covers := by
  unfold JetDesign.Covers JetDesign.IntegralNormaliser
  infer_instance

/-- The gain-side bit of `row_jet.compile_jet`. -/
def JetDesign.oneSidedKernel (D : JetDesign) : Bool :=
  D.z == 1 && D.origin == 0

/-- The normaliser points of C4′. The scalar factorial affects every row of the matrix. -/
def JetDesign.norm (D : JetDesign) : List NormPoint :=
  (D.factorials.map fun a => ⟨.fact, a.1, a.2 * D.H⟩) ++
    (D.basis.map fun a => ⟨.basis, a.1, a.2⟩)

/-- The exact optional offset payload of a C4′ run. -/
def JetRun.offsetParam (r : JetRun) : Param :=
  match r.offsets with
  | none => .none
  | some (a, b) => .list [.int a, .int b]

/-- C4′ point form from `readoff/universal/row_jet.py:compile_jet`. -/
def JetDesign.compile (D : JetDesign) : PointForm :=
  { pairing := .hankel, H := D.H, scale := D.scale,
    families := [{ segments := D.runs.map JetRun.segment, J := D.J }],
    norm := D.norm,
    rules := [⟨"jet", [("end_offsets", .list (D.runs.map JetRun.offsetParam)),
      ("one_sided_kernel", .bool D.oneSidedKernel), ("stride", .int (D.declaredStride : ℤ))]⟩] }

theorem JetDesign.compile_data (D : JetDesign) :
    D.compile.pairing = .hankel ∧ D.compile.H = D.H ∧
    D.compile.families = [{ segments := D.runs.map JetRun.segment, J := D.J }] ∧
    D.compile.norm = D.norm :=
  ⟨rfl, rfl, rfl, rfl⟩

end CatalanCore.Uniform.Content.Generic.HOL

