module

public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaPoles

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- The shared head parameters in the prime class, with moves in common-rank units. -/
structure LownerArmHead where
  label : ℕ
  shift : ℚ
  phase : ℚ
  move : ℚ

def LownerArmHead.cut (h : LownerArmHead) : LownerCutSource :=
  ⟨h.label, h.phase, -h.move⟩

/-- The conductor fixes both the head phases and prime parity. -/
def lownerArmConductor (shifts : List ℚ) : ℕ :=
  shifts.foldl (fun q s => q.lcm s.den) 2

@[irreducible]
def lownerArmUnits (shifts : List ℚ) : List ℕ :=
  (List.range (lownerArmConductor shifts)).filter fun u => u.gcd (lownerArmConductor shifts) == 1

/-- Common-rank parameters of one prime class in one declared mode. -/
structure LownerArmClass where
  sigma : ℚ
  heads : List LownerArmHead
  terms : List LownerHurwitzTerm

def LownerArmClass.upper (a : LownerArmClass) : ℚ :=
  1 + 2 * a.sigma

def LownerArmClass.lowerEnd (a : LownerArmClass) : ℚ :=
  a.heads.foldl (fun lo h => max lo ((h.shift.den : ℚ) * h.move)) a.sigma

def LownerArmClass.upperEnd (a : LownerArmClass) : ℚ :=
  a.heads.foldl (fun hi h => max hi ((a.upper + h.move) / h.phase)) 0

def LownerArmClass.periods (a : LownerArmClass) : ℕ :=
  ⌊a.upper / a.lowerEnd⌋₊ + 2

def LownerArmClass.cuts (a : LownerArmClass) : List LownerCutSource :=
  ⟨0, 0, 1⟩ :: ⟨1, 0, a.upper⟩ :: a.heads.map LownerArmHead.cut

@[irreducible]
def LownerArmClass.prefixes (a : LownerArmClass) :
    List (LownerHurwitzTerm × Array LownerDigit) :=
  a.terms.map fun t => (t, t.prefix a.periods)

@[irreducible]
def lownerArmClass (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) :
    LownerArmClass :=
  let sigma := M.suffix / (1 - M.suffix)
  let heads : List LownerArmHead := D.shifts.zipIdx.map fun (s, i) =>
    ⟨i + 2, s, (lownerLambdaPoleIndex s u : ℚ) / s.den, M.moveOf s / (1 - M.suffix)⟩
  let terms : List LownerHurwitzTerm := D.collectedTerms.filterMap fun (s, k, c) =>
    (heads.find? fun h : LownerArmHead => h.shift == s).map fun h =>
      ⟨h.label, h.phase, k, c⟩
  ⟨sigma, heads, terms⟩

/-- The §8 simple arm average uses all active head labels. -/
@[irreducible]
def LownerArmClass.simpleTerms (a : LownerArmClass) : List GuardedAffineInterval :=
  let lo := a.lowerEnd
  let hi := a.upperEnd
  let n := a.periods
  let sources := a.prefixes
  let heads := a.heads.map LownerArmHead.label
  let debit := -2 * (1 + a.sigma)
  ⟨0, lo, debit, 0⟩ ::
    lownerArmIndicesTerms debit (lownerLiveIndices lo hi a.cuts []) n heads sources

def lownerArmUnitAverage (units : List ℕ) (pieces : ℕ → List GuardedAffineInterval) :
    List GuardedAffineInterval :=
  let size : ℚ := units.length
  units.flatMap fun u => (pieces u).map fun t =>
    { t with intercept := t.intercept / size, slope := t.slope / size }

/-- The signed unit average of the simple arm in one mode. -/
@[irreducible]
def translatedArmSimpleModeTerms (D : TranslatedArmDesign) (M : TranslatedArmMode) :
    List GuardedAffineInterval :=
  lownerArmUnitAverage (lownerArmUnits D.shifts) (fun u => (lownerArmClass D M u).simpleTerms)

end CatalanCore.Uniform.Content.Generic.UR
