module

public import CatalanCore.Uniform.Content.Generic.HOL.DictGamma
public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

/-! The C8 and C8′ endpoint dictionaries. The raw input provenance is retained
alongside the normalised endpoint produced by HOL. -/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

def gammaReadList {α : Type} (f : Param → Option α) : Param → Option (List α)
  | .list xs => xs.mapM f
  | _ => none

def gammaReadInt : Param → Option ℤ
  | .int i => some i
  | _ => none

def gammaReadRat : Param → Option ℚ
  | .int i => some i
  | .rat q => some q
  | _ => none

def gammaReadStr : Param → Option String
  | .str s => some s
  | _ => none

def gammaIsNull : Param → Bool
  | .none => true
  | _ => false

@[simp] private theorem gamma_null_none : gammaIsNull .none = true := rfl
@[simp] private theorem gamma_null_list (l : List Param) : gammaIsNull (.list l) = false := rfl
@[simp] private theorem gamma_null_str (x : String) : gammaIsNull (.str x) = false := rfl

def gammaReadOpt {α : Type} (f : Param → Option α) (x : Param) : Option (Option α) :=
  if gammaIsNull x then some none else some <$> f x

private theorem gamma_list_roundtrip {α : Type} (put : α → Param) (get : Param → Option α)
    (h : ∀ x, get (put x) = some x) (xs : List α) :
    gammaReadList get (.list (xs.map put)) = some xs := by
  change (xs.map put).mapM get = _
  induction xs with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h, ih]

def gammaAffineParam (a : AffExpr) : Param :=
  .dict [("lin", .dict (a.lin.map fun x => (x.1, .rat x.2))), ("c", .rat a.const)]

def gammaAffineOfParam : Param → Option AffExpr
  | .int i => some { const := i }
  | .str s => some { lin := [(s, 1)] }
  | .dict [("lin", .dict lin), ("c", c)] => do
      let lin ← lin.mapM fun (s, q) => (s, ·) <$> gammaReadRat q
      let c ← gammaReadRat c
      return { lin, const := c }
  | _ => none

@[simp] private theorem gamma_affine_roundtrip (a : AffExpr) :
    gammaAffineOfParam (gammaAffineParam a) = some a := by
  obtain ⟨lin, c⟩ := a
  have h : (lin.map (fun x : String × ℚ => (x.1, Param.rat x.2))).mapM
      (fun x : String × Param => (x.1, ·) <$> gammaReadRat x.2) = some lin := by
    induction lin with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.mapM_cons, ih]; cases a; rfl
  change (show Option AffExpr from do
    let lin ← (lin.map (fun x : String × ℚ => (x.1, Param.rat x.2))).mapM
      (fun x : String × Param => (x.1, ·) <$> gammaReadRat x.2)
    let c ← gammaReadRat (.rat c)
    return AffExpr.mk lin c) = _
  rw [h]
  rfl

/-- IR0 start and bound expressions. Their nested operands retain HOL's
source representation, including named parameters. -/
inductive GammaExpr
  | affine (a : AffExpr)
  | max (terms : List Param)
  | min (terms : List Param)
  | sub (left right : Param)

def GammaExpr.toParam : GammaExpr → Param
  | .affine a => gammaAffineParam a
  | .max xs => .dict [("max", .list xs)]
  | .min xs => .dict [("min", .list xs)]
  | .sub x y => .dict [("sub", .list [x, y])]

def GammaExpr.ofParam : Param → Option GammaExpr
  | .dict [("max", .list xs)] => some (.max xs)
  | .dict [("min", .list xs)] => some (.min xs)
  | .dict [("sub", .list [x, y])] => some (.sub x y)
  | x => GammaExpr.affine <$> gammaAffineOfParam x

@[simp] private theorem gamma_expr_roundtrip (x : GammaExpr) :
    GammaExpr.ofParam x.toParam = some x := by
  cases x with
  | affine a =>
    change Option.map GammaExpr.affine (gammaAffineOfParam (gammaAffineParam a)) = _
    simp
  | max | min | sub => rfl

@[simp] private theorem gamma_null_expr (x : GammaExpr) : gammaIsNull x.toParam = false := by
  cases x <;> rfl

def gammaLexLE (x y : ℚ × ℚ) : Bool :=
  decide (x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2)

/-- Lexicographic direction and offset evaluation, as in IR0. The fuel is
bounded by the size of the source expression, and decreases through every operand. -/
def gammaEvalExpr (params : String → ℚ × ℚ) :
    ℕ → Param → Option (ℚ × ℚ)
  | 0, _ => none
  | fuel + 1, expr => do
      match ← GammaExpr.ofParam expr with
      | .affine a =>
          return ((a.lin.map (fun x => x.2 * (params x.1).1)).sum,
            a.const + (a.lin.map (fun x => x.2 * (params x.1).2)).sum)
      | .max xs => do
          let x :: xs ← xs.mapM (gammaEvalExpr params fuel) | none
          return xs.foldl (fun a b => if gammaLexLE a b then b else a) x
      | .min xs => do
          let x :: xs ← xs.mapM (gammaEvalExpr params fuel) | none
          return xs.foldl (fun a b => if gammaLexLE a b then a else b) x
      | .sub x y => do
          let x ← gammaEvalExpr params fuel x
          let y ← gammaEvalExpr params fuel y
          return (x.1 - y.1, x.2 - y.2)

/-- The term route is available exactly for a residue sum with a start. The
Barnes kernel and other kernel strings are still retained in the point form. -/
structure GammaSummand where
  num : List AffExpr
  den : List AffExpr
  order : ℕ
  start : Option GammaExpr
  kernel : Option String := none

def GammaSummand.termRoute (S : GammaSummand) : Prop :=
  S.start.isSome = true ∧ S.kernel.getD "sum" = "sum"

instance (S : GammaSummand) : Decidable S.termRoute := by unfold GammaSummand.termRoute; infer_instance

def gammaSummandParam (S : GammaSummand) : Param :=
  .dict [("num", .list (S.num.map gammaAffineParam)),
    ("den", .list (S.den.map gammaAffineParam)), ("r", .int S.order),
    ("t0", S.start.elim .none GammaExpr.toParam), ("kernel", S.kernel.elim .none .str)]

def gammaSummandOfParam : Param → Option GammaSummand
  | .dict [("num", num), ("den", den), ("r", .int r), ("t0", start), ("kernel", kernel)] => do
      let num ← gammaReadList gammaAffineOfParam num
      let den ← gammaReadList gammaAffineOfParam den
      let start ← gammaReadOpt GammaExpr.ofParam start
      let kernel ← gammaReadOpt gammaReadStr kernel
      return { num, den, order := r.toNat, start, kernel }
  | _ => none

@[simp] private theorem gamma_summand_roundtrip (S : GammaSummand) :
    gammaSummandOfParam (gammaSummandParam S) = some S := by
  obtain ⟨num, den, r, start, kernel⟩ := S
  cases start <;> cases kernel <;>
    simp [gammaSummandParam, gammaSummandOfParam, gammaReadOpt,
      gammaReadStr, gamma_list_roundtrip _ _ gamma_affine_roundtrip, gamma_affine_roundtrip]

@[simp] private theorem gamma_null_summand (S : GammaSummand) :
    gammaIsNull (gammaSummandParam S) = false := rfl

def gammaFactorialParam (f : FactorialTerm) : Param :=
  .list [gammaAffineParam f.arg, .int f.power]

def gammaFactorialOfParam : Param → Option FactorialTerm
  | .list [a, .int s] => (⟨·, s⟩) <$> gammaAffineOfParam a
  | _ => none

@[simp] private theorem gamma_factorial_roundtrip (f : FactorialTerm) :
    gammaFactorialOfParam (gammaFactorialParam f) = some f := by
  cases f
  simp [gammaFactorialParam, gammaFactorialOfParam]

/-- D_m powers keep the source expression tree for m, including max and min.
Lemma-specific payloads live in the open endpoint vocabulary. -/
inductive GammaDenominator
  | lcm (length : Param) (power : ℤ)
  | special (tag : String) (fields : List (String × Param))

def gammaDenomParam : GammaDenominator → Param
  | .lcm m s => .dict [("m", m), ("power", .int s)]
  | .special tag fields => .dict [("lemma", .str tag), ("data", .dict fields)]

def gammaDenomOfParam : Param → Option GammaDenominator
  | .dict [("m", m), ("power", .int s)] => some (.lcm m s)
  | .dict [("lemma", .str tag), ("data", .dict fields)] => some (.special tag fields)
  | _ => none

@[simp] private theorem gamma_denom_roundtrip (d : GammaDenominator) :
    gammaDenomOfParam (gammaDenomParam d) = some d := by cases d <;> rfl

/-- A normalized C8′ fibre. The source lists retain the terms of L0 and L1,
the marked point and affine exponent pairs, and the two Gamma lists. -/
structure GammaEulerFibre where
  inner : String
  outer : String
  vFactor : ℤ
  oneMinusV : ℤ
  moving : ℤ
  outerIndex : List (String × Param)
  L0 : List Param
  L1 : List Param
  points : List Param
  cycle : List Param
  num : List Param
  den : List Param
  twist : String
  prefactor : String
  hwCheck : String

def gammaFibreParam (F : GammaEulerFibre) : Param :=
  .dict [("inner", .str F.inner), ("outer", .str F.outer), ("v_factor", .int F.vFactor),
    ("one_minus_v", .int F.oneMinusV), ("moving", .int F.moving), ("outer_index", .dict F.outerIndex),
    ("L0", .list F.L0), ("L1", .list F.L1), ("points", .list F.points), ("cycle", .list F.cycle),
    ("gamma_points", .dict [("num", .list F.num), ("den", .list F.den), ("twist", .str F.twist),
      ("prefactor", .str F.prefactor)]), ("Hw_checked_at_z", .str F.hwCheck)]

def gammaFibreOfParam : Param → Option GammaEulerFibre
  | .dict [("inner", .str i), ("outer", .str o), ("v_factor", .int v), ("one_minus_v", .int w),
    ("moving", .int m), ("outer_index", .dict ix), ("L0", .list l0), ("L1", .list l1),
    ("points", .list pts), ("cycle", .list cyc), ("gamma_points", .dict [("num", .list num),
    ("den", .list den), ("twist", .str tw), ("prefactor", .str pre)]),
    ("Hw_checked_at_z", .str hw)] => some ⟨i, o, v, w, m, ix, l0, l1, pts, cyc, num, den, tw, pre, hw⟩
  | _ => none

@[simp] private theorem gamma_fibre_roundtrip (F : GammaEulerFibre) :
    gammaFibreOfParam (gammaFibreParam F) = some F := by cases F; rfl

structure GammaEulerData where
  factors : List Param
  zPower : Param
  fibres : List GammaEulerFibre
  notes : List Param
  /-- The resolved rational evaluation point, independent of fibre checks. -/
  point : Option ℚ := none
  /-- The selected continuation cycle, when the integral specifies one. -/
  cycle : Option String := none

def gammaEulerParam (E : GammaEulerData) : Param :=
  .dict [("factors", .list E.factors), ("z_power", E.zPower),
    ("fibres", .list (E.fibres.map gammaFibreParam)), ("notes", .list E.notes),
    ("point", E.point.elim .none .rat), ("cycle", E.cycle.elim .none .str)]

def gammaEulerOfParam : Param → Option GammaEulerData
  | .dict [("factors", .list fs), ("z_power", z), ("fibres", gs), ("notes", .list ns),
      ("point", p), ("cycle", c)] => do
      let fibres ← gammaReadList gammaFibreOfParam gs
      let point ← gammaReadOpt gammaReadRat p
      let cycle ← gammaReadOpt gammaReadStr c
      return ⟨fs, z, fibres, ns, point, cycle⟩
  | .dict [("factors", .list fs), ("z_power", z), ("fibres", gs), ("notes", .list ns)] => do
      let gs ← gammaReadList gammaFibreOfParam gs
      return ⟨fs, z, gs, ns, none, none⟩
  | _ => none

@[simp] private theorem gamma_euler_roundtrip (E : GammaEulerData) :
    gammaEulerOfParam (gammaEulerParam E) = some E := by
  obtain ⟨fs, z, gs, ns, point, cycle⟩ := E
  cases point <;> cases cycle <;>
    simp [gammaEulerParam, gammaEulerOfParam, gammaReadOpt, gammaIsNull, gammaReadRat,
      gammaReadStr, gamma_list_roundtrip _ _ gamma_fibre_roundtrip]

@[simp] private theorem gamma_null_euler (E : GammaEulerData) :
    gammaIsNull (gammaEulerParam E) = false := rfl

/-- The C8 endpoint after the optional Euler-to-summand conversion, or the
C8′ endpoint of one instantiated double integral. -/
structure GammaDesign where
  scale : String := "n"
  params : List (String × (ℤ × ℤ))
  summand : Option GammaSummand
  nForm : List FactorialTerm
  nInv : List FactorialTerm
  lemmaDenominators : Option (List GammaDenominator)
  admissible : List AffExpr
  termOrbit : Option String
  euler2 : Option GammaEulerData := none
  provenance : List (String × Param) := []

def gammaParamEntry (x : String × (ℤ × ℤ)) : String × Param :=
  (x.1, .list [.int x.2.1, .int x.2.2])

def gammaReadParamEntry : String × Param → Option (String × (ℤ × ℤ))
  | (key, .list [.int d, .int o]) => some (key, d, o)
  | _ => none

/-- Direction and offset of a parameter at the base point. -/
def GammaDesign.paramLine (D : GammaDesign) (key : String) : ℚ × ℚ :=
  match D.params.find? (fun x => x.1 == key) with
  | some x => (x.2.1, x.2.2)
  | none => (0, 0)

/-- The parameter line evaluated at scale n. -/
def GammaDesign.paramAt (D : GammaDesign) (n : ℕ) (key : String) : ℚ :=
  let x := D.paramLine key
  x.1 * n + x.2

/-- Evaluate the start at the requested scale. Zeroing the directions
makes the start expression's min and max compare the evaluated values. -/
noncomputable def GammaDesign.gammaStartAt? (D : GammaDesign) (n : ℕ) (S : GammaSummand) : Option ℚ := do
  let start ← S.start
  let x ← gammaEvalExpr (fun key => (0, D.paramAt n key)) (sizeOf start.toParam) start.toParam
  return x.2

/-- The exact summand dictionary at one scale. -/
noncomputable def GammaDesign.gammaDataAt? (D : GammaDesign) (n : ℕ) (S : GammaSummand) : Option GammaData := do
  let start ← D.gammaStartAt? n S
  return
    { gammas := (S.num.map fun a => ⟨a, 1, .num⟩) ++ (S.den.map fun a => ⟨a, 1, .den⟩)
      order := S.order
      start := { const := start }
      nForm := D.nForm
      nInv := D.nInv
      admissible := D.admissible }

/-- A normalized factorial summand or a double Euler endpoint is routed.
The fibre grid check is reported in the endpoint, and the compiler does
not discard the design on its account. Orbit admissibility is also read later. -/
def GammaDesign.Covers (D : GammaDesign) : Prop :=
  D.summand.isSome = true ∨ D.lemmaDenominators.isSome = true ∨ D.euler2.isSome = true

instance (D : GammaDesign) : Decidable D.Covers := by unfold GammaDesign.Covers; infer_instance

def GammaDesign.compile (D : GammaDesign) : PointForm :=
  let fields :=
    [("params", Param.dict (D.params.map gammaParamEntry)),
     ("summand", D.summand.elim .none gammaSummandParam),
     ("N_form", .list (D.nForm.map gammaFactorialParam)),
     ("N_inv", .list (D.nInv.map gammaFactorialParam)),
     ("lemma_denominators", D.lemmaDenominators.elim .none fun ds => .list (ds.map gammaDenomParam)),
     ("admissible", .list (D.admissible.map gammaAffineParam)),
     ("term_orbit", D.termOrbit.elim .none .str)]
  let fields := fields ++ D.euler2.elim [] (fun E => [("euler2", gammaEulerParam E)])
  { pairing := .linear, scale := D.scale, H := 1, endpoints := [.data fields],
    provenance := D.provenance }

def GammaDesign.ofPointForm? (P : PointForm) : Option GammaDesign := do
  let .linear := P.pairing | none
  let [.data fs] := P.endpoints | none
  if P.H ≠ 1 then none else
    let .dict ps ← lookupParam fs "params" | none
    let ps ← ps.mapM gammaReadParamEntry
    let sm ← lookupParam fs "summand" >>= gammaReadOpt gammaSummandOfParam
    let nf ← lookupParam fs "N_form" >>= gammaReadList gammaFactorialOfParam
    let ni ← lookupParam fs "N_inv" >>= gammaReadList gammaFactorialOfParam
    let ld ← lookupParam fs "lemma_denominators" >>= gammaReadOpt (gammaReadList gammaDenomOfParam)
    let adm ← lookupParam fs "admissible" >>= gammaReadList gammaAffineOfParam
    let orbit ← lookupParam fs "term_orbit" >>= gammaReadOpt gammaReadStr
    let euler ← gammaReadOpt gammaEulerOfParam ((lookupParam fs "euler2").getD .none)
    return ⟨P.scale, ps, sm, nf, ni, ld, adm, orbit, euler, P.provenance⟩

theorem GammaDesign.ofPointForm?_compile (D : GammaDesign) :
    GammaDesign.ofPointForm? D.compile = some D := by
  obtain ⟨scale, ps, sm, nf, ni, ld, adm, orbit, euler, provenance⟩ := D
  have hps : (ps.map gammaParamEntry).mapM gammaReadParamEntry = some ps := by
    induction ps with
    | nil => rfl
    | cons a l ih => cases a; simp [List.mapM_cons, gammaParamEntry, gammaReadParamEntry, ih]
  cases sm <;> cases ld <;> cases orbit <;> cases euler <;>
    simp [GammaDesign.ofPointForm?, GammaDesign.compile, lookupParam, hps,
      gammaReadOpt, gammaReadStr,
      gamma_list_roundtrip _ _ gamma_factorial_roundtrip,
      gamma_list_roundtrip _ _ gamma_affine_roundtrip,
      gamma_list_roundtrip _ _ gamma_denom_roundtrip]

end CatalanCore.Uniform.Content.Generic.HOL
