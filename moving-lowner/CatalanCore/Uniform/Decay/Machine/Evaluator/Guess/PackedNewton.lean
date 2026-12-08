module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Guess.Propose
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Compile

@[expose] public section

/-! Untrusted fixed-point Newton arithmetic. Every intermediate polynomial stays
Kronecker packed. A parallel mask rounds all slots after each product; only the
final Y and G are decoded. All returned data still goes through the checkers. -/
namespace CatalanCore.Uniform.Decay.Machine.Guess.PackedNewton

abbrev ZC := ℤ × ℤ

def add (x y : ZC) : ZC := (x.1 + y.1, x.2 + y.2)
def sub (x y : ZC) : ZC := (x.1 - y.1, x.2 - y.2)
def rawMul (x y : ZC) : ZC := (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1)

structure Config where
  B : ℕ
  width : ℕ
  count : ℕ
  base : ℤ
  modulus : ℤ
  offset : ℤ
  roundedOffset : ℤ
  mask : ℕ
  unit : ℕ
  bias : ℕ

def config (B width count : ℕ) : Config :=
  let base : ℕ := 2 ^ width
  let modulus : ℕ := 2 ^ (width * count)
  let U : ℕ := (modulus - 1) / (base - 1)
  let bias : ℕ := 2 ^ (width - 2)
  ⟨B, width, count, base, modulus, bias * U, (bias / 2 ^ B) * U,
    U * (2 ^ (width - B) - 1), U, bias⟩

def shrink (c : Config) (count : ℕ) : Config := config c.B c.width count

def roundedWord (c : Config) (z : ℤ) : ℤ :=
  (((((z + c.offset) % c.modulus).toNat >>> c.B) &&& c.mask : ℕ) : ℤ) - c.roundedOffset

def roundAt (c : Config) (shift : ℕ) (z : ℤ) : ℤ :=
  let mask := c.unit * (2 ^ (c.width - shift) - 1)
  let offset := (c.bias / 2 ^ shift) * c.unit
  (((((z + c.offset) % c.modulus).toNat >>> shift) &&& mask : ℕ) : ℤ) - offset

def mul (c : Config) (x y : ZC) : ZC :=
  if x = (0, 0) ∨ y = (0, 0) then (0, 0) else
    let z := rawMul x y
    (roundedWord c z.1, roundedWord c z.2)

def one (c : Config) : ZC := ((2 : ℤ) ^ c.B, 0)

def digit (c : Config) (z : ℤ) : ℤ := (z + c.base / 2) % c.base - c.base / 2

def inverseAux (c : Config) (f : ZC) : ℕ → ℕ → ZC → ZC
  | 0, _, g => g
  | fuel + 1, k, g =>
    let k' := min c.count (2 * k)
    let d := shrink c k'
    let e := sub ((2 : ℤ) * 2 ^ (2 * c.B), 0) (rawMul f g)
    let v := rawMul g e
    let g' := (roundAt d (2 * c.B) v.1, roundAt d (2 * c.B) v.2)
    inverseAux c f fuel k' g'

def inverse (c : Config) (f : ZC) : ZC :=
  let a := digit c f.1
  let b := digit c f.2
  let d := a * a + b * b
  let S : ℤ := 2 ^ (2 * c.B)
  let g := (a * S / d, -b * S / d)
  if c.count ≤ 1 then g else inverseAux c f (c.count.log2 + 1) 1 g

structure Prepared where
  B : ℕ
  width : ℕ
  P : List (List ZC)
  dP : List (List ZC)
  num : List (List ZC)
  den : List (List ZC)

def rows {n : ℕ} (B : ℕ) (p : List (Term n)) (xd : Fin n → ℚ) : List (List ZC) :=
  let terms := p.map fun m => (Propose.encode B (gscale (EvaluatorSparse.parameterProduct xd m.e) (m.a, m.b)), m.i, m.j)
  let nt := (p.map Term.i).foldl max 0 + 1
  let ny := (p.map Term.j).foldl max 0 + 1
  let result := (List.range ny).map fun j => (List.range nt).map fun i =>
    terms.foldl (fun acc m => if m.2.1 = i ∧ m.2.2 = j then add acc m.1 else acc) (0, 0)
  result.map fun row => (row.reverse.dropWhile (fun z => z == (0, 0))).reverse

def prepare {n : ℕ} (A : CurveIntegral n) (xd : Fin n → ℚ) (B : ℕ) : Prepared :=
  let P := rows B A.P xd
  let dP := rows B (derivY A.P) xd
  let num := rows B A.num xd
  let den := rows B A.den xd
  let mass := (P ++ dP ++ num ++ den).foldl (fun acc row =>
    row.foldl (fun s z => s + z.1.natAbs + z.2.natAbs) acc) 0
  let degree := max (max P.length dP.length) (max num.length den.length)
  let width := (degree + 4) * B + mass.log2 + 97
  let width := if width % 64 = 0 then width + 1 else width
  ⟨B, width, P, dP, num, den⟩

/-- Reuse the already specialized exact coefficient table; no parameter scan. -/
def preparedRows (B : ℕ) (p : Fast.Packing.PreparedPolynomial) : List (List ZC) :=
  let scale : ℤ := 2^B
  p.rows.map fun row =>
    let values := row.map fun z => (z.re*scale/p.denominator,z.im*scale/p.denominator)
    (values.reverse.dropWhile (fun z => z == (0,0))).reverse

def prepareFromIntegral {n : ℕ} (d : Fast.Packing.PreparedIntegral n) (B : ℕ) : Prepared :=
  let P := preparedRows B d.residual
  let dP := preparedRows B d.derivative
  let num := preparedRows B d.numerator
  let den := preparedRows B d.denominator
  let mass := (P ++ dP ++ num ++ den).foldl (fun acc row =>
    row.foldl (fun s z => s + z.1.natAbs + z.2.natAbs) acc) 0
  let degree := max (max P.length dP.length) (max num.length den.length)
  let width := (degree+4)*B+mass.log2+97
  let width := if width%64=0 then width+1 else width
  ⟨B,width,P,dP,num,den⟩

def bindT (c : Config) (rows : List (List ZC)) (ts : ZC) : List ZC :=
  rows.map fun row => row.foldr (fun a v => if v = (0, 0) then a else add a (mul c ts v)) (0, 0)

def evalRaw (B : ℕ) (ys : ZC) : List ZC → ZC × ℕ
  | [] => ((0, 0), 0)
  | a :: cols =>
    let (v, k) := evalRaw B ys cols
    if k = 0 then (a, 1) else
      let s : ℤ := 2 ^ (B * k)
      (add (rawMul ys v) (a.1 * s, a.2 * s), k + 1)

def evalY (c : Config) (cols : List ZC) (ys : ZC) : ZC :=
  let (v, k) := evalRaw c.B ys cols
  if k ≤ 1 then v else (roundAt c (c.B * (k - 1)) v.1, roundAt c (c.B * (k - 1)) v.2)

def newton (c : Config) (P dP : List ZC) : ℕ → ℕ → ZC → ZC
  | 0, _, y => y
  | fuel + 1, k, y =>
    let k' := min c.count (2 * k)
    let d := shrink c k'
    let y' := sub y (mul d (evalY d P y) (inverse d (evalY d dP y)))
    newton c P dP fuel k' y'

def scalarNewton (c : Config) (P dP : List ZC) : ℕ → ZC → ZC
  | 0, w => w
  | fuel + 1, w =>
    let f := evalY c P w
    let s := evalY c dP w
    let fr := digit c f.1
    let fi := digit c f.2
    let sr := digit c s.1
    let si := digit c s.2
    let den := sr * sr + si * si
    let scale : ℤ := 2 ^ c.B
    let delta := ((fr * sr + fi * si) * scale / den, (fi * sr - fr * si) * scale / den)
    if delta = (0, 0) then w else scalarNewton c P dP fuel (sub w delta)

def root (d : Prepared) (y₀ : Gaussian) : ZC :=
  let c := config d.B d.width 1
  let t := Propose.encode d.B (1 / 2, 0)
  let P := bindT c d.P t
  let dP := bindT c d.dP t
  scalarNewton c P dP (d.B.log2 + 3) (Propose.encode d.B y₀)

def solve (d : Prepared) (m : ℕ) (t₀ h : ℚ) (w : Gaussian) : Propose.Series × Propose.Series × ZC :=
  let c := config d.B d.width (m + 1)
  let ts₀ := Propose.encode d.B (t₀, 0)
  let ts₁ := Propose.encode d.B (h, 0)
  let ts := add ts₀ (rawMul (c.base, 0) ts₁)
  let P := bindT c d.P ts
  let dP := bindT c d.dP ts
  let num := bindT c d.num ts
  let den := bindT c d.den ts
  let c₁ := shrink c 1
  let w₁ := scalarNewton c₁ P dP (d.B.log2 + 2) (Propose.encode d.B w)
  let y := newton c P dP ((m + 1).log2 + 1) 1 w₁
  let g := mul c (evalY c num y) (inverse c (evalY c den y))
  let q := inverse c₁ (evalY c₁ dP y)
  ((Propose.unpack c.base (m + 1) y.1).zip (Propose.unpack c.base (m + 1) y.2),
   (Propose.unpack c.base (m + 1) g.1).zip (Propose.unpack c.base (m + 1) g.2), q)

end CatalanCore.Uniform.Decay.Machine.Guess.PackedNewton
