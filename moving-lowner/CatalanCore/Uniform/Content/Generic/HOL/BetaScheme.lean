module

public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

/-!
# The matched Beta–Cauchy design, dictionary item C6′ (ledger entry C07; consumer R9-β, C10)

A Beta–Cauchy design is given by:
- the exponent `β`;
- the shape `(n, b, q, g, h)` per unit of the scale;
- the moment-column coefficients `(cP, cD)`;
- the content basis (`raw` or `lattice`, the reader's `content_basis`).

HOL compiles it (`readoff/universal/hol_pairing_pade.py`, `compile_beta`) to a Padé point form whose
local data are data endpoints:
- at `0`: contact order `L = n + b + q` (multiplicity 2) and free-`U` order `A + 1` (multiplicity 1),
  with `A = b + q + 2g`;
- at `∞`: degrees `H = C + h` (for `P`, `D`; multiplicity 2) and `C = L + g` (for `S`, `U`);
- at `+1`: exponent `1 − β`, zero order `h`, node `+1`; at `−1`: exponent `1 − β`, node `−1`;
- the column: window start `b` (multiplicity 1), difference order `q`, coefficients `(cP, cD)`;
- the coset: the pole coset `β`.

The rule `beta_cauchy` carries the content basis.  `BetaScheme.compile` builds exactly these
endpoints.  `PointForm.betaScheme?` reads them back as HOL's `point_data` does: it recovers
`g = C − L`, `n = L − b − q`, `β = 1 − exponent`, and checks `H − C = h`, equal exponents at `±1`,
`A = b + q + 2g` and pole coset `β`.  `compile_betaScheme` is the round trip.  The derived orders
are definitions, and the read-back lemmas recover the shape from them.

`BetaScheme.Covers` requires nonnegative shape orders and a Beta exponent in `(0, 1]`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- The content basis of a Beta–Cauchy design (the reader's `content_basis`, default `raw`). -/
inductive BetaBasis
  | raw
  | lattice
  deriving DecidableEq

def BetaBasis.toStr : BetaBasis → String
  | .raw => "raw"
  | .lattice => "lattice"

def BetaBasis.ofStr? (s : String) : Option BetaBasis :=
  if s = "raw" then some .raw else if s = "lattice" then some .lattice else none

theorem BetaBasis.ofStr?_toStr (c : BetaBasis) : BetaBasis.ofStr? c.toStr = some c := by
  cases c <;> decide

/-- A Beta–Cauchy design (dictionary item C6′). -/
structure BetaScheme where
  beta : ℚ
  n : ℚ
  b : ℚ
  q : ℚ
  g : ℚ
  h : ℚ
  cP : ℚ := 2
  cD : ℚ := -3 / 2
  basis : BetaBasis := .raw

namespace BetaScheme

variable (S : BetaScheme)

/-- The contact order at `0`. -/
def L : ℚ := S.n + S.b + S.q

/-- The free-`U` threshold: the free order at `0` is `A + 1`. -/
def A : ℚ := S.b + S.q + 2 * S.g

/-- The degree bound of `S`, `U` at infinity. -/
def C : ℚ := S.L + S.g

/-- The degree bound of `P`, `D` at infinity. -/
def Hdeg : ℚ := S.C + S.h

theorem n_eq : S.n = S.L - S.b - S.q := by unfold L; ring

theorem g_eq : S.g = S.C - S.L := by unfold C; ring

theorem h_eq : S.h = S.Hdeg - S.C := by unfold Hdeg; ring

theorem A_eq : S.A = S.b + S.q + 2 * (S.C - S.L) := by unfold A C; ring

/-- The data endpoints of the design, as HOL's `compile_beta` writes them. -/
def endpoints : List EndPoint :=
  [.data [("point", .str "0"), ("contact_order", .rat S.L), ("contact_mult", .int 2),
      ("free_U_order", .rat (S.A + 1)), ("free_U_mult", .int 1)],
    .data [("point", .str "inf"), ("degree_PD", .rat S.Hdeg), ("degree_mult", .int 2),
      ("degree_SU", .rat S.C)],
    .data [("point", .str "1"), ("exponent", .rat (1 - S.beta)), ("zero_order", .rat S.h),
      ("node", .int 1)],
    .data [("point", .str "-1"), ("exponent", .rat (1 - S.beta)), ("node", .int (-1))],
    .data [("point", .str "column"), ("window_start", .rat S.b), ("window_mult", .int 1),
      ("difference_order", .rat S.q), ("cP", .rat S.cP), ("cD", .rat S.cD)],
    .data [("point", .str "coset"), ("pole_coset", .rat S.beta)]]

/-- The rule `beta_cauchy` of the design, as HOL's `compile_beta` writes it. -/
def rule : LocalRule :=
  { rule := "beta_cauchy",
    params := [("row", .str "R9-beta"),
      ("windows", .str "orders at 0, inf, column; exponents at +-1"),
      ("content_basis", .str S.basis.toStr)] }

/-- C6′: the Padé point form of the design (scale `N`). -/
def compile : PointForm :=
  { pairing := .pade, scale := "N", H := 1, endpoints := S.endpoints, rules := [S.rule] }

/-- The Beta dictionary guard requires nonnegative orders and an exponent in `(0, 1]`. -/
def Covers : Prop :=
  0 ≤ S.n ∧ 0 ≤ S.b ∧ 0 ≤ S.q ∧ 0 ≤ S.g ∧ 0 ≤ S.h ∧ 0 < S.beta ∧ S.beta ≤ 1

instance : Decidable S.Covers := by unfold Covers; infer_instance

theorem compile_pairing : S.compile.pairing = .pade := rfl

end BetaScheme

/-- The fields of the data endpoint at the point named `s` (HOL's `E[s]`). -/
def _root_.CatalanCore.Uniform.Content.Generic.UR.PointForm.dataAt? (pf : PointForm) (s : String) :
    Option (List (String × Param)) :=
  pf.endpoints.findSome? fun e =>
    match e with
    | .data fs =>
      match lookupParam fs "point" with
      | some (.str t) => if t = s then some fs else none
      | _ => none
    | _ => none

/-- The rational field named `k` of an endpoint. -/
def BetaScheme.field? (fs : List (String × Param)) (k : String) : Option ℚ :=
  lookupParam fs k >>= Param.toRat?

/-- The Beta–Cauchy design of a point form, read from its data endpoints and the `beta_cauchy` rule as
HOL's `point_data` reads them. -/
def BetaScheme.ofPointForm? (pf : PointForm) : Option BetaScheme := do
  let e0 ← pf.dataAt? "0"
  let eInf ← pf.dataAt? "inf"
  let e1 ← pf.dataAt? "1"
  let em1 ← pf.dataAt? "-1"
  let col ← pf.dataAt? "column"
  let cos ← pf.dataAt? "coset"
  let L ← BetaScheme.field? e0 "contact_order"
  let A1 ← BetaScheme.field? e0 "free_U_order"
  let H ← BetaScheme.field? eInf "degree_PD"
  let C ← BetaScheme.field? eInf "degree_SU"
  let h ← BetaScheme.field? e1 "zero_order"
  let ex ← BetaScheme.field? e1 "exponent"
  let exm ← BetaScheme.field? em1 "exponent"
  let b ← BetaScheme.field? col "window_start"
  let q ← BetaScheme.field? col "difference_order"
  let cP ← BetaScheme.field? col "cP"
  let cD ← BetaScheme.field? col "cD"
  let pc ← BetaScheme.field? cos "pole_coset"
  let r ← pf.rules.find? fun r => r.rule == "beta_cauchy"
  let basis ← match lookupParam r.params "content_basis" with
    | some (.str s) => BetaBasis.ofStr? s
    | _ => none
  if H - C = h ∧ exm = ex ∧ A1 - 1 = b + q + 2 * (C - L) ∧ pc = 1 - ex then
    some { beta := 1 - ex, n := L - b - q, b, q, g := C - L, h, cP, cD, basis }
  else none

/-- The Beta–Cauchy design of a point form. -/
def _root_.CatalanCore.Uniform.Content.Generic.UR.PointForm.betaScheme? (pf : PointForm) :
    Option BetaScheme :=
  BetaScheme.ofPointForm? pf

/-- The read-back of a compiled design, before its checks are evaluated. -/
theorem BetaScheme.ofPointForm?_compile (S : BetaScheme) :
    BetaScheme.ofPointForm? S.compile =
      if S.Hdeg - S.C = S.h ∧ 1 - S.beta = 1 - S.beta ∧ S.A + 1 - 1 = S.b + S.q + 2 * (S.C - S.L) ∧
          S.beta = 1 - (1 - S.beta) then
        some (BetaScheme.mk (1 - (1 - S.beta)) (S.L - S.b - S.q) S.b S.q (S.C - S.L) S.h S.cP S.cD
          S.basis)
      else none := by
  obtain ⟨beta, n, b, q, g, h, cP, cD, basis⟩ := S
  cases basis <;> rfl

/-- **Round trip**: the design read off its compiled point form is the design. -/
theorem BetaScheme.compile_betaScheme (S : BetaScheme) : S.compile.betaScheme? = some S := by
  rw [PointForm.betaScheme?, BetaScheme.ofPointForm?_compile]
  obtain ⟨beta, n, b, q, g, h, cP, cD, basis⟩ := S
  simp only [BetaScheme.Hdeg, BetaScheme.C, BetaScheme.L, BetaScheme.A]
  split_ifs with hc
  · congr 1
    congr 1 <;> ring
  · exact absurd ⟨by ring, trivial, by ring, by ring⟩ hc

/-- G's D58 design, as a check of the derived orders: `(58, 9, 3, 5, 3)`, `β = 1/2`. -/
example : (BetaScheme.mk (1 / 2) 58 9 3 5 3 2 (-3 / 2) .raw).L = 70 ∧
    (BetaScheme.mk (1 / 2) 58 9 3 5 3 2 (-3 / 2) .raw).A = 22 ∧
    (BetaScheme.mk (1 / 2) 58 9 3 5 3 2 (-3 / 2) .raw).C = 75 ∧
    (BetaScheme.mk (1 / 2) 58 9 3 5 3 2 (-3 / 2) .raw).Hdeg = 78 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [BetaScheme.L, BetaScheme.A, BetaScheme.C, BetaScheme.Hdeg]

/-- The D58 design read back from its point form. -/
example : (BetaScheme.mk (1 / 2) 58 9 3 5 3 2 (-3 / 2) .raw).compile.betaScheme? =
    some (BetaScheme.mk (1 / 2) 58 9 3 5 3 2 (-3 / 2) .raw) :=
  BetaScheme.compile_betaScheme _

end CatalanCore.Uniform.Content.Generic.HOL
