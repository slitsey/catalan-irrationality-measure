module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-!# The computable presentation of the rational data of an EP (DF08 graph, definition node `EPComputable`)

The EP's rational data (the kernel quotient and reflections, `V''` of every field, the plane maps) are
`RatFunc ℚ` for their semantics (`EP.lean`, unchanged lemmas). `RatFunc.num` and `RatFunc.denom` are
noncomputable in Mathlib, so the five EP checks that read them (`sitesCheck`, `atomCheck`, `clearCheck`,
`tailCheck`, `contourNullCheck`) cannot be evaluated by the kernel on a root's EP. Here each datum is STORED as
its presentation: the coefficient lists of a numerator and a monic denominator (low degree first) with a Bézout
certificate `a · num + b · den = 1` for their coprimality. `RatFunL.check` is a list computation; the datum is
`RatFunL.toRatFun`. The leaves `RatFunL.CheckSound` (a checked presentation IS `RatFunc.num` / `RatFunc.denom`)
and `ListCFPEq` (`EPChecks.lean`) let the five checks read the lists with their soundness theorems unchanged. -/
namespace CatalanCore.Uniform.Decay.Machine

/-- The polynomial of a coefficient list (low degree first). -/
noncomputable def listPoly (l : List ℚ) : Polynomial ℚ :=
  ((List.range l.length).map fun i => Polynomial.C (l.getD i 0) * Polynomial.X ^ i).sum

/-- Sum of coefficient lists. -/
def listAddQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: listAddQ p q

/-- Product of coefficient lists (structural on the first factor). -/
def listMulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => listAddQ (q.map (a * ·)) (0 :: listMulQ p q)

/-- The list without its trailing zero coefficients. -/
def listTrim (l : List ℚ) : List ℚ := (l.reverse.dropWhile (· == 0)).reverse

/-- A rational function with rational coefficients, as stored in an EP: numerator, monic denominator, and a
Bézout certificate `bezA · num + bezB · den = 1` of their coprimality (all low degree first). -/
structure RatFunL where
  num : List ℚ
  den : List ℚ
  bezA : List ℚ
  bezB : List ℚ

instance : Inhabited RatFunL := ⟨⟨[0], [1], [0], [1]⟩⟩

/-- The computed check of a presentation: the denominator is monic and the certificate gives `1`. -/
def RatFunL.check (p : RatFunL) : Bool :=
  p.den.getLast? == some 1 &&
    listTrim (listAddQ (listMulQ p.bezA p.num) (listMulQ p.bezB p.den)) == [1]

/-- The rational function of a presentation. -/
noncomputable def RatFunL.toRatFun (p : RatFunL) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (listPoly p.num) /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (listPoly p.den)

/-- **`RatFunL.CheckSound`** (leaf of the definition node `EPComputable`). A checked presentation is the
normalised numerator and denominator: `RatFunc.num` and `RatFunc.denom` of its rational function (coprime by
the certificate, monic by the check; `RatFunc.num_div_eq_of_coprime`, `RatFunc.denom_div_eq_of_coprime`; the
list arithmetic is `listPoly` of a sum and a product). *Size: about 150 lines.* -/
def RatFunL.CheckSound : Prop :=
  ∀ p : RatFunL, p.check = true →
    RatFunc.num p.toRatFun = listPoly p.num ∧ RatFunc.denom p.toRatFun = listPoly p.den

end CatalanCore.Uniform.Decay.Machine
