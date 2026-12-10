module

public import CatalanCore.Uniform.Content.Generic.UR.ShellsIRCircle
public import CatalanCore.Uniform.Content.Generic.UR.RowIRContinuumGuard
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The audited shell reader on the typed Barnes first-tale point form. -/
namespace CatalanCore.Uniform.Content.Generic.UR

open HOL Finset

structure IRShellPoint (α : Type) where
  num : Fin 4 → α
  den : Fin 4 → α

def IRShellPoint.map {α β : Type} (f : α → β) (P : IRShellPoint α) : IRShellPoint β :=
  ⟨f ∘ P.num, f ∘ P.den⟩

def irShellIntegerLine (D : GammaDesign) (x : AffExpr) : Option (ℤ × ℤ) :=
  irGammaIntegerLine? D x

def irShellAffinePoint? (D : GammaDesign) : Option (IRShellPoint (ℤ × ℤ)) := do
  let S ← D.summand
  if S.kernel != some "barnes_sin2" then none else
    let [a0, a1, a2, a3] ← S.num.mapM (irShellIntegerLine D) | none
    let [b0, b1, b2, b3] ← S.den.mapM (irShellIntegerLine D) | none
    some ⟨![a0, a1, a2, a3], ![b0, b1, b2, b3]⟩

def irShellInterlacing (P : IRShellPoint ℤ) : Prop :=
  (∀ j : Fin 3, 0 ≤ P.den j.castSucc ∧ ∀ i, P.den j.castSucc ≤ P.num i) ∧
    ∀ i, P.num i < P.den 3

local instance (P : IRShellPoint ℤ) : Decidable (irShellInterlacing P) := by
  unfold irShellInterlacing
  infer_instance

def irShellDegree (P : IRShellPoint ℤ) : ℤ :=
  (∑ i, P.num i) - ∑ i, P.den i

def irShellMinDen (P : IRShellPoint ℤ) : ℤ :=
  (List.ofFn P.den).foldl min (P.den 0)

/-- HOL's odd-prime bulk condition, using the actual integer positions. -/
def irShellBulk (P : IRShellPoint ℤ) (p : ℕ) : Prop :=
  p % 2 ≠ 0 ∧ 2 * P.den 3 + irShellDegree P + 2 + (irShellMinDen P).natAbs < (p : ℤ)^2

local instance (P : IRShellPoint ℤ) (p : ℕ) : Decidable (irShellBulk P p) := by
  unfold irShellBulk
  infer_instance

def irShellNormalizerRung (P : IRShellPoint ℤ) (p : ℤ) : ℤ :=
  (P.den 3 - P.num 3 - 1) / p -
    ∑ j : Fin 3, (P.num j.castSucc - P.den j.castSucc) / p

/-- The circle summary of the base shell. In the certified permutation
orbit, the normalizer transport leaves this summary unchanged. -/
def irShellPointRead (A : IRShellPoint (ℤ × ℤ)) (n p : ℕ) : Option ℤ :=
  let P := A.map fun x => x.1 * (n : ℤ) + x.2
  if irShellInterlacing (A.map Prod.fst) ∧ irShellInterlacing P ∧ irShellBulk P p then
    irShellCircleRead (List.ofFn P.num) (List.ofFn P.den) p (irShellNormalizerRung P p)
  else none

def irShellBaseRead (D : GammaDesign) (n p : ℕ) : Option ℤ := do
  let A ← irShellAffinePoint? D
  irShellPointRead A n p

end CatalanCore.Uniform.Content.Generic.UR
