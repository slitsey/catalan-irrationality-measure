module

public import CatalanCore.Uniform.Content.Machine.IntEval.IntDeq
public import CatalanCore.Uniform.Content.Machine.IntEval.IntForm
public import CatalanCore.Uniform.Content.Generic.UR.GuardedTermsTail

/-! # Packed literals: structural decoders

A table of integer-evaluator data is written as ONE `raw_ints%` list and read back by the
decoders below.  They are plain structural functions with no theorems: every use is a kernel
equality of the decoded value against a computed value, so a wrong decoder fails a check and
cannot prove anything false.  Layouts (all integers):
* run: `lo.num lo.den hi.num hi.den a b`
* head entry: `|env| env.. lo.num lo.den hi.num hi.den n runs..` (`n = -1`: `none`)
* tail entry: `|env| (c l q)*.. lo.num lo.den hi.num hi.den n pieces..`, piece = `lo.num lo.den hi.num hi.den a.c a.l a.q b.c b.l b.q` (`n = -1`: `none`)
* tail term: `ng (slope.n slope.d icpt.n icpt.d strict)*ng aConst aLin bConst bLin bQuad` (each `n d`)
* pairs: `(n d n d)*`; logs: `(p n d)*`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

/-- A rational from numerator and denominator. -/
def packQ (n d : ℤ) : ℚ := Rat.divInt n d

/-- `fuel` runs. -/
def decRunsF : ℕ → List ℤ → List (R F) × List ℤ
  | 0, l => ([], l)
  | n + 1, a :: b :: c :: d :: e :: f :: rest =>
    let r := decRunsF n rest
    (⟨⟨a, b.toNat⟩, ⟨c, d.toNat⟩, (e, f)⟩ :: r.1, r.2)
  | _, l => ([], l)

/-- `fuel` head entries. -/
def decHeadTable : ℕ → List ℤ → List ((List ℤ × Pt × Pt) × Option (List (R F)))
  | 0, _ => []
  | k + 1, el :: rest =>
    let env := rest.take el.toNat
    match rest.drop el.toNat with
    | a :: b :: c :: d :: cnt :: r2 =>
      if cnt < 0 then ((env, ⟨a, b.toNat⟩, ⟨c, d.toNat⟩), none) :: decHeadTable k r2
      else
        let rr := decRunsF cnt.toNat r2
        ((env, ⟨a, b.toNat⟩, ⟨c, d.toNat⟩), some rr.1) :: decHeadTable k rr.2
    | _ => []
  | _, _ => []

/-- `fuel` triples. -/
def decIPs : ℕ → List ℤ → List Tail.IP × List ℤ
  | 0, l => ([], l)
  | n + 1, c :: l :: q :: rest =>
    let r := decIPs n rest
    (⟨c, l, q⟩ :: r.1, r.2)
  | _, l => ([], l)

/-- `fuel` series pieces. -/
def decPieces : ℕ → List ℤ → List (Tail.IPc Tail.Sc) × List ℤ
  | 0, l => ([], l)
  | n + 1, a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: rest =>
    let r := decPieces n rest
    (⟨⟨⟨a, b.toNat⟩, ⟨c, d.toNat⟩⟩, ⟨⟨e, f, g⟩, ⟨h, i, j⟩⟩⟩ :: r.1, r.2)
  | _, l => ([], l)

def decSer (n : ℕ) (l : List ℤ) : List (Tail.IPc Tail.Sc) := (decPieces n l).1

/-- `fuel` tail entries. -/
def decTailTable : ℕ → List ℤ → List ((List Tail.IP × Tail.ISpan) × Option (List (Tail.IPc Tail.Sc)))
  | 0, _ => []
  | k + 1, el :: rest =>
    let ev := decIPs el.toNat rest
    match ev.2 with
    | a :: b :: c :: d :: cnt :: r2 =>
      if cnt < 0 then ((ev.1, ⟨⟨a, b.toNat⟩, ⟨c, d.toNat⟩⟩), none) :: decTailTable k r2
      else
        let rr := decPieces cnt.toNat r2
        ((ev.1, ⟨⟨a, b.toNat⟩, ⟨c, d.toNat⟩⟩), some rr.1) :: decTailTable k rr.2
    | _ => []
  | _, _ => []

/-- `ng` guards. -/
def decGuards : ℕ → List ℤ → List RootAtom × List ℤ
  | 0, l => ([], l)
  | n + 1, a :: b :: c :: d :: s :: rest =>
    let r := decGuards n rest
    (⟨packQ a b, packQ c d, decide (s ≠ 0)⟩ :: r.1, r.2)
  | _, l => ([], l)

/-- `fuel` tail terms. -/
def decTerms : ℕ → List ℤ → List RootTailTerm
  | 0, _ => []
  | k + 1, ng :: rest =>
    let g := decGuards ng.toNat rest
    match g.2 with
    | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: r2 =>
      ⟨g.1, ⟨packQ a1 a2, packQ a3 a4, packQ a5 a6, packQ a7 a8, packQ a9 a10⟩⟩ :: decTerms k r2
    | _ => []
  | _, _ => []

/-- Pairs `(q, c)` of rationals. -/
def decPairs : List ℤ → List (ℚ × ℚ)
  | a :: b :: c :: d :: rest => (packQ a b, packQ c d) :: decPairs rest
  | _ => []

/-- Logs `(p, c)`. -/
def decLogs : List ℤ → List (ℕ × ℚ)
  | p :: n :: d :: rest => (p.toNat, packQ n d) :: decLogs rest
  | _ => []

end CatalanCore.Uniform.Content.Generic.UR.IntEval
