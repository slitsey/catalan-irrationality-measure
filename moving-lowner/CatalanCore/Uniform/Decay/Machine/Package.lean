module

public import CatalanCore.Uniform.Decay.Machine.TrialForm
public import CatalanCore.Uniform.Decay.Machine.Krawczyk
public import CatalanCore.Uniform.Decay.Machine.Eval.Assemble

@[expose] public section

/-!# DF05 restated: the type package and the solve's output (PERIOD-SPEC §10.3, §10.12.1, §10.13.1)

A root is its design (`DecayRootInput` in `Curve.lean`). What a construction type contributes is the
`TypePackage`: uniform formulas of the design (no case split on a design value). The solve (DF10) returns a
`SolveOutput` per chart; nothing is proved about the solve, every output is consumed only through the
checks.

Readings recorded in NOTES-restate.md: `fam` and `scale` are per design (a polynomial family depends on
the design); consumers take the chart package `ch : ChartPkg Design` explicitly (a `SolveOutput k` does not
say which chart it belongs to); `openGuess` returns `ℕ → ℚ` (the opened chart's arity is an `Option`).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign

deriving instance DecidableEq for RatInterval
deriving instance DecidableEq for CatalanCore.Uniform.Decay.Class.CurveSign.ClosedFormComplexExpr

/-! ## The chart package and the type package (D300, D301) -/

/-- One chart's package: everything that depends on the curve takes `ρ`. -/
structure ChartPkg (Design : Type) where
  /-- unknowns of THIS chart (the opened chart has more) -/
  n : ℕ
  form : Design → ℚ → CurveForm n
  trial : Design → ℚ → (ep : EP) → TrialForm ep n
  /-- ORDINAL sheet data only (R11) -/
  skeleton : Design → ℚ → CurveMarking n
  principal : Design → ℚ → ℕ → PrincipalCert n
  /-- Newton start at the start of the path (exact at the base) -/
  guess : Design → ℚ → Fin n → ℚ

/-- Which chart a design and `ρ` lie in (the shape rule's explicit chart change). -/
inductive ChartChoice | plateau | opened

/-- P8, the shape rule, interface only (D230): from the wall equations, or a finite list of candidate
shapes, each solved and checked. -/
inductive ShapeRule (Design : Type) (n : ℕ)
  | walls (chart : Design → Option (CurveMarking n))
  | candidates (cands : Design → List (CurveMarking n))

/-- The type package (D301). Every field is a uniform formula of its arguments (lint `no_design_case_split`,
§10.13.1): per-type constants are allowed, per-root numbers are not. -/
structure TypePackage (Design : Type) where
  compile : Design → ℚ → EP
  fam : Design → PolyFamily
  scale : (d : Design) → (fam d).ι → ℕ
  /-- the ball exponent the certificate checks (`α` of the potentials' power modulus, F5 of `CurveFacts`): a uniform
  formula of the design and `ρ`, positive -/
  alpha : Design → ℚ → ℚ
  alpha_pos : ∀ (d : Design) (ρ : ℚ), 0 < alpha d ρ
  plateau : ChartPkg Design
  opened : Option (ChartPkg Design)
  /-- chart change: the opening expansion of the plateau curve (a type formula) -/
  openGuess : (d : Design) → (ρ : ℚ) → (Fin plateau.n → ℚ) → ℕ → ℚ
  shape : ShapeRule Design plateau.n
  chartAt : Design → ℚ → ChartChoice
  /-- a design of the SAME type whose curve is exactly known -/
  base : Design → Design
  /-- `d₀ = base d, …, d_N = d`, in the type's OWN design space -/
  path : Design → List Design
  /-- computed test of the geometric corollary's hypothesis; a heuristic (§10.13.1) -/
  plateauCheck : Design → Bool
  resultBits : Design → ℕ

/-! ## The solve's output (D212, §10.12.1) -/

/-- Everything the solve returns (untrusted until checked). -/
structure SolveOutput (n : ℕ) where
  marking : CurveMarking n
  boxes : CertifiedParameters n
  rho : ℚ

inductive Solved {Design : Type} (pkg : TypePackage Design)
  | plateau (so : SolveOutput pkg.plateau.n)
  | opened (h : pkg.opened.isSome) (so : SolveOutput ((pkg.opened.get h).n))

/-! ## The root input's generated pieces -/

/-- The curve of a root at a solve output: the output's `ρ` is the `ρ` of the form (R1). -/
def DecayRootInput.curve {Design : Type} (ch : ChartPkg Design) (r : DecayRootInput Design)
    (so : SolveOutput ch.n) : IntrinsicSolvedCurveData ch.n :=
  ⟨ch.form r.design so.rho, so.marking⟩

/-- The EP is compiled from the design by the type, as the form is generated: a root never supplies it. -/
def DecayRootInput.epRecord {Design : Type} (pkg : TypePackage Design) (r : DecayRootInput Design)
    (ρ : ℚ) : EP :=
  pkg.compile r.design ρ

def DecayRootInput.check {Design : Type} (ch : ChartPkg Design) (r : DecayRootInput Design)
    (so : SolveOutput ch.n) : Bool :=
  (r.curve ch so).check && so.boxes.check && decide (0 < so.rho)

/-! ## Settings from the design (D202, §10.13.1) -/

/-- The 1-norm of a rational matrix (max absolute column sum). -/
def matNorm1 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  (List.finRange n).foldl (fun m j => max m ((List.finRange n).foldl (fun s i => s + |M i j|) 0)) 0

/-- Stage two of the settings (R4): `ofBits (resultBits + guard)` with `guard` from the Krawczyk data
`(J, A)` of the solve (`J` the Jacobian midpoint, `A` its inverse). Soundness never depends on settings. -/
def Settings.ofDesign {Design : Type} {n : ℕ} (pkg : TypePackage Design) (d : Design)
    (J A : Matrix (Fin n) (Fin n) ℚ) : Settings :=
  Settings.ofBits (pkg.resultBits d + (Nat.clog 2 (1 + ⌈matNorm1 A * matNorm1 J⌉₊) + 8))

end CatalanCore.Uniform.Decay.Machine
