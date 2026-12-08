module

public import CatalanCore.Uniform.Content.Generic.HOL.Dict

@[expose] public section

/-!
# HOL's C1 design dictionary

The profile provides the scaled family. Exact affine strings and
fixed factors remain available to the local readers through typed
design data and the compiled provenance.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- A numeric literal in a C1 dictionary. Its JSON number or string
representation is retained when writing provenance. -/
inductive C1Number
  | integer (value : ℤ)
  | integerString (value : ℤ)
  | fractionString (numerator : ℤ) (denominator : ℕ)

def C1Number.value : C1Number → ℚ
  | .integer n | .integerString n => n
  | .fractionString a b => (a : ℚ) / (b : ℚ)

def C1Number.toParam : C1Number → Param
  | .integer n => .int n
  | .integerString n => .str (toString n)
  | .fractionString a b => .str (toString a ++ "/" ++ toString b)

/-- A nonempty scaled window with the multiplicity of a zero or pole. -/
structure C1ProfileRun where
  lo : C1Number
  hi : C1Number
  multiplicity : ℕ
  ordered : lo.value < hi.value

def C1ProfileRun.toParam (R : C1ProfileRun) : Param :=
  .list [R.lo.toParam, R.hi.toParam, .int R.multiplicity]

def C1ProfileRun.zeroGamma (R : C1ProfileRun) : GammaFactor :=
  ⟨R.hi.value, R.lo.value, R.multiplicity⟩

def C1ProfileRun.poleGamma (R : C1ProfileRun) : GammaFactor :=
  ⟨R.lo.value, R.hi.value, R.multiplicity⟩

/-- Values stored as `[constant, slope]` in the string design. -/
structure C1Affine where
  constant : C1Number
  slope : C1Number

def C1Affine.eval (a : C1Affine) (h : ℕ) : ℚ :=
  a.constant.value + a.slope.value * (h : ℚ)

def C1Affine.toParam (a : C1Affine) : Param :=
  .list [a.constant.toParam, a.slope.toParam]

structure C1StringRun where
  start : C1Affine
  step : ℤ
  count : C1Affine
  order : ℤ

def C1StringRun.toParam (R : C1StringRun) : Param :=
  .dict [("start", R.start.toParam), ("step", .int R.step),
    ("count", R.count.toParam), ("order", .int R.order)]

structure C1StringDesign where
  d : ℕ
  fixed : List (C1Number × ℤ)
  poleCosets : List C1Number
  runs : List C1StringRun

def C1StringDesign.toParam (D : C1StringDesign) : Param :=
  .dict [
    ("d", .int D.d),
    ("fixed", .list (D.fixed.map fun a => .list [a.1.toParam, .int a.2])),
    ("pole_cosets", .list (D.poleCosets.map C1Number.toParam)),
    ("runs", .list (D.runs.map C1StringRun.toParam))]

structure C1Parameterisation where
  a : ℤ
  b : String
  z0 : String
  note : String

def C1Parameterisation.toParam (D : C1Parameterisation) : Param :=
  .dict [("a", .int D.a), ("b", .str D.b), ("z0", .str D.z0), ("note", .str D.note)]

structure C1Instance where
  q : ℤ
  z0 : C1Number

def C1Instance.toParam (D : C1Instance) : Param :=
  .dict [("q", .int D.q), ("z0", D.z0.toParam)]

/-- The native C1 dictionary emitted by HOL for a rational summand. -/
structure C1Design where
  scale : String
  H : C1Number
  J : ℕ
  zeros : List C1ProfileRun
  poles : List C1ProfileRun
  normaliser : List (C1Number × C1Number)
  basis : List (C1Number × C1Number)
  z : String
  z0 : Option C1Number := none
  reflection : Bool
  truncateAtDim : Bool
  start : Option C1Number := none
  startOffset : Option C1Number := none
  centerOrder : Option ℤ := none
  nodeCosets : Option (List C1Number) := none
  character : Option (List (ℕ × C1Number)) := none
  stringDesign : Option C1StringDesign := none
  instances : Option (List C1Instance) := none
  parametric : Option C1Parameterisation := none
  /-- Descriptive keys and other source values preserved in provenance. -/
  provenance : List (String × Param) := []

/-- The full C1 dictionary. Optional absent keys are omitted. The
typed values are authoritative when a key is also present in the
original provenance. -/
def C1Design.compiledProvenance (S : C1Design) : List (String × Param) :=
  let numberPairs (data : List (C1Number × C1Number)) : Param :=
    .list (data.map fun entry => .list [entry.1.toParam, entry.2.toParam])
  let characterParam (data : List (ℕ × C1Number)) : Param :=
    .dict (data.map fun entry => (toString entry.1, entry.2.toParam))
  let fields : List (String × Option Param) := [
    ("scale", some (.str S.scale)),
    ("H", some S.H.toParam),
    ("J", some (.int S.J)),
    ("zeros", some (.list (S.zeros.map C1ProfileRun.toParam))),
    ("poles", some (.list (S.poles.map C1ProfileRun.toParam))),
    ("normaliser", some (numberPairs S.normaliser)),
    ("basis", some (numberPairs S.basis)),
    ("z", some (.str S.z)),
    ("z0", S.z0.map C1Number.toParam),
    ("reflection", some (.bool S.reflection)),
    ("truncate_at_dim", some (.bool S.truncateAtDim)),
    ("start", S.start.map C1Number.toParam),
    ("start_offset", S.startOffset.map C1Number.toParam),
    ("center_order", S.centerOrder.map Param.int),
    ("node_cosets", S.nodeCosets.map (fun xs => .list (xs.map C1Number.toParam))),
    ("character", S.character.map characterParam),
    ("string_design", S.stringDesign.map C1StringDesign.toParam),
    ("instances", S.instances.map (fun xs => .list (xs.map C1Instance.toParam))),
    ("parametric", S.parametric.map C1Parameterisation.toParam)
  ]
  (fields.filterMap fun (name, value) => value.map fun v => (name, v)) ++
    S.provenance.filter (fun field => !(fields.any fun f => f.1 == field.1))

def C1Design.compiledCharacter (S : C1Design) : Option CharData :=
  S.character.map fun entries =>
    { modulus := (entries.foldl (fun m (a : ℕ × C1Number) => max m a.1) 0).succ
      value := fun i => ((entries.find? fun a => a.1 == i).map fun a => a.2.value).getD 0
      pos := Nat.succ_pos _ }

def C1Design.compiledNorm (S : C1Design) : List NormPoint :=
  (S.normaliser.map fun a => ⟨.fact, a.1.value, a.2.value⟩) ++
    (S.basis.map fun a => ⟨.basis, a.1.value, a.2.value⟩)

/-- The common Gamma profile used by the older split theory. -/
def C1Design.toSplitScheme (S : C1Design) : SplitScheme where
  factors := S.zeros.map C1ProfileRun.zeroGamma ++ S.poles.map C1ProfileRun.poleGamma
  twist := if S.z = "1" then none else some (.sym S.z)
  start := S.start.map C1Number.value
  reflection := S.reflection
  centerOrder := S.centerOrder
  J := S.J
  coset := (S.startOffset.map C1Number.value).getD 0
  H := S.H.value
  norm := S.compiledNorm

/-- The C1 point form retains the family flags, resolved twist, and
the complete design provenance. -/
def C1Design.compile (S : C1Design) : PointForm where
  pairing := .hankel
  scale := S.scale
  H := S.H.value
  families := [{ S.toSplitScheme.family with
    truncateAtDim := S.truncateAtDim
    character := S.compiledCharacter }]
  norm := S.compiledNorm
  z0 := S.z0.map fun z => .rat z.value
  provenance := S.compiledProvenance

theorem C1Design.compile_families (S : C1Design) :
    S.compile.families = [{ S.toSplitScheme.family with
      truncateAtDim := S.truncateAtDim, character := S.compiledCharacter }] := rfl

theorem C1Design.compile_families_eq_split (S : C1Design)
    (hT : S.truncateAtDim = false) (hχ : S.character = none) :
    S.compile.families = S.toSplitScheme.compile.families := by
  rw [C1Design.compile_families]
  simp only [C1Design.compiledCharacter, hχ, Option.map_none, hT]
  rfl

/-- The compiled C1 profile uses the emitted zero and pole windows
with their original signed multiplicities. -/
theorem C1Design.family_segments (S : C1Design) :
    S.toSplitScheme.family.segments =
      (S.zeros.map fun R => ⟨R.lo.value, R.hi.value, (R.multiplicity : ℤ)⟩) ++
      (S.poles.map fun R => ⟨R.lo.value, R.hi.value, -(R.multiplicity : ℤ)⟩) := by
  simp only [SplitScheme.family, C1Design.toSplitScheme, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro R _
    simp [GammaFactor.segment, C1ProfileRun.zeroGamma, R.ordered]
  · apply List.map_congr_left
    intro R _
    simp [GammaFactor.segment, C1ProfileRun.poleGamma, not_lt_of_ge R.ordered.le]

/-- A resolved rational C1 description has the value of the twist
in its dictionary. -/
abbrev ResolvedC1Design := {S : C1Design // S.z0.isSome}

def ResolvedC1Design.z (S : ResolvedC1Design) : ℚ :=
  (S.val.z0.get S.property).value

end CatalanCore.Uniform.Content.Generic.HOL
