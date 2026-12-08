module
public import CatalanCore.Uniform.Root.ClassDRow19ReadsData
public import CatalanCore.Uniform.Root.ClassDRow19ReadsG0
public import CatalanCore.Uniform.Root.ClassDRow19ReadsG1
public import CatalanCore.Uniform.Root.ClassDRow19ReadsG2
public import CatalanCore.Uniform.Root.ClassDRow19ReadsG3
public import CatalanCore.Uniform.Root.ClassDRow19ReadsG4
public import CatalanCore.Uniform.Root.ClassDRow19ReadsG5
public import CatalanCore.Uniform.Root.ClassDRow19ReadsG6
import all CatalanCore.Uniform.Root.ClassDRow19ReadsData
import all CatalanCore.Uniform.Root.ClassDRow19ReadsG0
import all CatalanCore.Uniform.Root.ClassDRow19ReadsG1
import all CatalanCore.Uniform.Root.ClassDRow19ReadsG2
import all CatalanCore.Uniform.Root.ClassDRow19ReadsG3
import all CatalanCore.Uniform.Root.ClassDRow19ReadsG4
import all CatalanCore.Uniform.Root.ClassDRow19ReadsG5
import all CatalanCore.Uniform.Root.ClassDRow19ReadsG6
import all CatalanCore.Uniform.Content.Generic.UR.LownerArmCounted
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR

/-- The seventy block reads of row 19, as a literal list in key order. -/
def r19Reads : List (LownerArmSide × LownerArmSide) :=
  r19ReadsG0 ++ r19ReadsG1 ++ r19ReadsG2 ++ r19ReadsG3 ++ r19ReadsG4 ++ r19ReadsG5 ++ r19ReadsG6

/-- The literal read table. -/
def r19Table : List (LownerArmReadKey × (LownerArmSide × LownerArmSide)) := r19Keys.zip r19Reads

theorem r19_periods : r19AA.periods = 19 := by decide +kernel

theorem r19Reads_eq : r19Keys.map (lownerReadWindowKey 19 r19Src) = r19Reads := by
  simp only [r19Keys, r19Reads, List.map_append, r19Reads_g0, r19Reads_g1, r19Reads_g2,
    r19Reads_g3, r19Reads_g4, r19Reads_g5, r19Reads_g6]

private theorem map_pair_eq_zip {α β : Type} (f : α → β) (l : List α) :
    l.map (fun k => (k, f k)) = l.zip (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- The literal table is the read table the generator builds. -/
theorem r19Table_eq :
    r19Table = lownerArmReadTable (lownerReadWindowKey r19AA.periods r19SRC) r19KEYS := by
  rw [lownerArmReadTable_eq, r19Keys_eq, r19Src_eq, r19_periods, map_pair_eq_zip, r19Reads_eq]
  rfl

/-- The body of `lownerArmIndicesTerms` with its read table supplied. -/
def r19IndicesTermsWith (debit : ℚ) (indices : List LownerFormulaIndex) (periods : ℕ)
    (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (table : List (LownerArmReadKey × (LownerArmSide × LownerArmSide))) :
    List GuardedAffineInterval :=
  let key := fun i w => lownerWindowKey i heads sources w
  let read := lownerReadWindowKey periods sources
  indices.flatMap fun i =>
    let counts := i.groups.windows.map fun w =>
      lownerApplyWindowRead (lownerArmPaired sources) w (lownerLookupRead read table (key i w))
    lownerWinningTerms i.band (lownerArmCandidateForms debit counts)

/-- `lownerArmIndicesTerms` equals its body with `table` replaced by any equal table. -/
theorem r19IndicesTerms_of_table (debit : ℚ) (indices : List LownerFormulaIndex) (periods : ℕ)
    (heads : List ℕ) (sources : List (LownerHurwitzTerm × Array LownerDigit))
    (table : List (LownerArmReadKey × (LownerArmSide × LownerArmSide)))
    (hT : table = lownerArmReadTable (lownerReadWindowKey periods sources)
      ((indices.flatMap fun i => i.groups.windows.map
        (fun w => lownerWindowKey i heads sources w)).eraseDups)) :
    lownerArmIndicesTerms debit indices periods heads sources =
      r19IndicesTermsWith debit indices periods heads sources table := by
  subst hT
  unfold lownerArmIndicesTerms r19IndicesTermsWith
  rfl

end CatalanCore.Uniform.ClassD
