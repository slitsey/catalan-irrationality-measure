module

public import CatalanCore.Uniform.Content.Generic.HOL.Hyper
public import CatalanCore.Uniform.Content.Generic.HOL.FrameBridge

@[expose] public section

/-!
C10, the hypergeometric Hankel dictionary. The rule payload follows
`readoff/universal/hol_hypergeom.py`; the recurrence uses `HGData`.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open CatalanCore.Uniform.Content.Generic.UR

/-- C10 after the signed Gamma slopes have been expanded and the points
shifted by the start. Their list order is retained in the point rule. -/
structure HGDesign where
  alpha : List ℚ
  beta : List ℚ
  Z : ℚ
  start : ℤ
  startWeight : ℚ
  test : String
  constants : Param
  gammaNumerators : List (ℤ × String)
  gammaDenominators : List (ℤ × String)
  gammaTwist : String
  provenance : List (String × Param) := []

namespace HGDesign

def ratio (D : HGDesign) : HGData ℚ :=
  ⟨D.alpha, D.beta, D.Z⟩

def rank (D : HGDesign) : ℕ :=
  max D.alpha.length D.beta.length

/-- C10 Hankel compiles every decoded payload. The reader's reduced,
balanced and prime guards are independent of compilation. -/
def Covers (_ : HGDesign) : Prop := True

instance (D : HGDesign) : Decidable D.Covers := by
  unfold Covers
  infer_instance

def normaliser (D : HGDesign) : List NormPoint :=
  if D.test = "binomial" then [⟨.basis, 1, -2⟩] else []

def gammaParam (factor : ℤ × String) : Param :=
  .list [.int factor.1, .str factor.2]

def rule (D : HGDesign) : LocalRule :=
  { rule := "hypergeom"
    params := [("A", .list (D.alpha.map Param.rat)),
      ("B", .list (D.beta.map Param.rat)),
      ("Z", .rat D.Z),
      ("wks", .rat D.startWeight),
      ("ks", .int D.start),
      ("test", .str D.test),
      ("r", .int D.rank),
      ("balanced", .bool (decide (D.alpha.length = D.beta.length))),
      ("constants", D.constants),
      ("gamma_num", .list (D.gammaNumerators.map gammaParam)),
      ("gamma_den", .list (D.gammaDenominators.map gammaParam)),
      ("z", .str D.gammaTwist)] }

def compile (D : HGDesign) : PointForm :=
  { pairing := .hankel
    norm := D.normaliser
    rules := [D.rule]
    z0 := some (.rat D.Z)
    freeConstants := (List.range D.rank).map fun j ↦ "L(k^" ++ toString j ++ ")"
    provenance := D.provenance }

def rat? : Param → Option ℚ
  | .rat q => some q
  | .int i => some (i : ℚ)
  | _ => none

def gamma? : Param → Option (ℤ × String)
  | .list [.int slope, .str shift] => some (slope, shift)
  | _ => none

private theorem rat_mapM (xs : List ℚ) :
    xs.mapM (rat? ∘ Param.rat) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rat?, ih]

private theorem gamma_mapM (xs : List (ℤ × String)) :
    xs.mapM (gamma? ∘ gammaParam) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [gamma?, gammaParam, ih]

/-- Read back the C10 Hankel data from the first hypergeometric rule,
as the Python point reader does. -/
def ofPointForm? (pf : PointForm) : Option HGDesign := do
  let r ← pf.rules.find? fun r ↦ r.rule == "hypergeom"
  let some (.list a) := lookupParam r.params "A" | none
  let some (.list b) := lookupParam r.params "B" | none
  let Z ← lookupParam r.params "Z" >>= rat?
  let wks ← lookupParam r.params "wks" >>= rat?
  let some (.int ks) := lookupParam r.params "ks" | none
  let some (.str test) := lookupParam r.params "test" | none
  let constants ← lookupParam r.params "constants"
  let some (.list num) := lookupParam r.params "gamma_num" | none
  let some (.list den) := lookupParam r.params "gamma_den" | none
  let some (.str z) := lookupParam r.params "z" | none
  let alpha ← a.mapM rat?
  let beta ← b.mapM rat?
  let numerators ← num.mapM gamma?
  let denominators ← den.mapM gamma?
  return ⟨alpha, beta, Z, ks, wks, test, constants, numerators, denominators, z, pf.provenance⟩

theorem ofPointForm_compile (D : HGDesign) : ofPointForm? D.compile = some D := by
  cases D
  simp [ofPointForm?, compile, rule, lookupParam, rat?, rat_mapM, gamma_mapM]

end HGDesign

end CatalanCore.Uniform.Content.Generic.HOL
