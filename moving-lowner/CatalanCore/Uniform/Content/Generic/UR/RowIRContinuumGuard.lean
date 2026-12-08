module

public import CatalanCore.Uniform.Content.Generic.HOL.GammaDesign
public import CatalanCore.Uniform.Content.Generic.UR.RowIRAffineEventually
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The equal-direction, equal-offset test used by IR7's continuum route. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- The direction and offset of an affine Gamma shift at one orbit point. -/
def irShiftLine (par : String → ℚ × ℚ) (a : AffExpr) : ℚ × ℚ :=
  let line (key : String) := if key = "n" then ((1 : ℚ), (0 : ℚ)) else par key
  ((a.lin.map (fun x => x.2 * (line x.1).1)).sum,
    a.const + (a.lin.map (fun x => x.2 * (line x.1).2)).sum)

/-- Evaluating the direction and offset recovers the exact Gamma slot
used by the dictionary at every scale. -/
theorem ir_shift_line_eval (D : GammaDesign) (a : AffExpr) (n : ℕ) :
    a.evalAt n (D.paramAt n) =
      (irShiftLine D.paramLine a).1 * (n : ℚ) + (irShiftLine D.paramLine a).2 := by
  let line (k : String) : ℚ × ℚ := if k = "n" then (1, 0) else D.paramLine k
  have hline (k : String) :
      (if k = "n" then (n : ℚ) else D.paramAt n k) =
        (line k).1 * (n : ℚ) + (line k).2 := by
    by_cases he : k = "n" <;> simp [line, he, GammaDesign.paramAt]
  have hsum (xs : List (String × ℚ)) :
      (xs.map fun t => t.2 * ((line t.1).1 * (n : ℚ) + (line t.1).2)).sum =
        (xs.map fun t => t.2 * (line t.1).1).sum * (n : ℚ) +
          (xs.map fun t => t.2 * (line t.1).2).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  unfold AffExpr.evalAt irShiftLine
  simp only [hline, hsum, line]
  ring

def irIntegerLine? (x : ℚ × ℚ) : Option (ℤ × ℤ) :=
  if x.1.den = 1 ∧ x.2.den = 1 then some (x.1.num, x.2.num) else none

theorem ir_int_line_cast_of_decode {x : ℚ × ℚ} {y : ℤ × ℤ}
    (h : irIntegerLine? x = some y) :
    (y.1 : ℚ) = x.1 ∧ (y.2 : ℚ) = x.2 := by
  by_cases he : x.1.den = 1 ∧ x.2.den = 1
  · have h' : (x.1.num, x.2.num) = y := by simpa [irIntegerLine?, he] using h
    rw [← h']
    exact ⟨(Rat.den_eq_one_iff _).mp he.1, (Rat.den_eq_one_iff _).mp he.2⟩
  · simp [irIntegerLine?, he] at h

def irGammaIntegerLine? (D : GammaDesign) (a : AffExpr) : Option (ℤ × ℤ) :=
  irIntegerLine? (irShiftLine D.paramLine a)

theorem ir_gamma_int_line_eval (D : GammaDesign) (a : AffExpr) (y : ℤ × ℤ) (n : ℕ)
    (h : irGammaIntegerLine? D a = some y) :
    a.evalAt n (D.paramAt n) = (irIntLineAt y n : ℚ) := by
  obtain ⟨h₁, h₂⟩ := ir_int_line_cast_of_decode h
  rw [ir_shift_line_eval, irIntLineAt, Int.cast_add, Int.cast_mul, Int.cast_natCast, h₁, h₂]

theorem ir_gamma_int_line_floor (D : GammaDesign) (a : AffExpr) (y : ℤ × ℤ) (n : ℕ)
    (h : irGammaIntegerLine? D a = some y) :
    ⌊a.evalAt n (D.paramAt n)⌋ = irIntLineAt y n := by
  rw [ir_gamma_int_line_eval D a y n h, Int.floor_intCast]

/-- A term-route orbit point has no sliver if equal directions of two
Gamma shifts always carry the same exact offset. -/
def irSliverFreeAt (S : GammaSummand) (par : String → ℚ × ℚ) : Bool :=
  let shifts := S.num ++ S.den
  shifts.all fun a => shifts.all fun b =>
    decide ((irShiftLine par a).1 = (irShiftLine par b).1 →
      (irShiftLine par a).2 = (irShiftLine par b).2)

/-- The native IR7 test on the already admissible orbit. The reader's
identity mode uses the first member, and a disabled term route has no test. -/
def irContinuumEQ (D : GammaDesign) (orbit : List (String → ℚ × ℚ)) : Bool :=
  match D.summand with
  | none => true
  | some S =>
    if ¬ S.termRoute then true
    else
      match D.termOrbit.getD "identity" with
      | "none" => true
      | "identity" => (orbit.take 1).all (irSliverFreeAt S)
      | _ => orbit.all (irSliverFreeAt S)

theorem ir_sliver_free_at_iff (S : GammaSummand) (par : String → ℚ × ℚ) :
    irSliverFreeAt S par = true ↔
      ∀ a ∈ S.num ++ S.den, ∀ b ∈ S.num ++ S.den,
        (irShiftLine par a).1 = (irShiftLine par b).1 →
          (irShiftLine par a).2 = (irShiftLine par b).2 := by
  simp only [irSliverFreeAt, List.all_eq_true, decide_eq_true_eq]

end CatalanCore.Uniform.Content.Generic.UR
