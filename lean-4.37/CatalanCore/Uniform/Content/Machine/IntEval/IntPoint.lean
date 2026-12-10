module

public import CatalanCore.Uniform.Content.Machine.HeadCompileRanges

/-! # Integer evaluator, IE0: unnormalised integer points

A point `num / den` with `den > 0`, compared by cross multiplication in `Int`.  The Bool
comparisons agree with the order of `ℚ` on well-formed points (`Pt.Ok`).  No `Rat` arithmetic is
needed to compare or combine points; `toRat` is used only in the soundness statements and once per
output run.
-/

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR.IntEval

/-- A point `num / den`, not normalised. -/
structure Pt where
  num : ℤ
  den : ℕ

/-- Well-formed: positive denominator. -/
def Pt.Ok (p : Pt) : Prop := 0 < p.den

def Pt.toRat (p : Pt) : ℚ := (p.num : ℚ) / (p.den : ℚ)

def Pt.lt (a b : Pt) : Bool := decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))
def Pt.le (a b : Pt) : Bool := decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))
def Pt.eq (a b : Pt) : Bool := decide (a.num * (b.den : ℤ) = b.num * (a.den : ℤ))
def Pt.max (a b : Pt) : Pt := if a.lt b then b else a
def Pt.min (a b : Pt) : Pt := if a.lt b then a else b
/-- The midpoint, unnormalised. -/
def Pt.mid (a b : Pt) : Pt := ⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), 2 * a.den * b.den⟩

/-- The point of a rational, from its numerator and denominator projections. -/
def Pt.ofRat (q : ℚ) : Pt := ⟨q.num, q.den⟩

theorem Pt.ofRat_ok (q : ℚ) : (Pt.ofRat q).Ok := q.den_pos

theorem Pt.ofRat_toRat (q : ℚ) : (Pt.ofRat q).toRat = q := by
  simp [Pt.ofRat, Pt.toRat, Rat.num_div_den]

variable {a b : Pt}

private theorem cross_lt (ha : a.Ok) (hb : b.Ok) :
    a.toRat < b.toRat ↔ a.num * (b.den : ℤ) < b.num * (a.den : ℤ) := by
  unfold Pt.toRat
  have h1 : (0 : ℚ) < a.den := by exact_mod_cast ha
  have h2 : (0 : ℚ) < b.den := by exact_mod_cast hb
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

private theorem cross_le (ha : a.Ok) (hb : b.Ok) :
    a.toRat ≤ b.toRat ↔ a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ) := by
  unfold Pt.toRat
  have h1 : (0 : ℚ) < a.den := by exact_mod_cast ha
  have h2 : (0 : ℚ) < b.den := by exact_mod_cast hb
  rw [div_le_div_iff₀ h1 h2]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem Pt.lt_iff (ha : a.Ok) (hb : b.Ok) : a.lt b = true ↔ a.toRat < b.toRat := by
  rw [cross_lt ha hb]; simp [Pt.lt]

theorem Pt.le_iff (ha : a.Ok) (hb : b.Ok) : a.le b = true ↔ a.toRat ≤ b.toRat := by
  rw [cross_le ha hb]; simp [Pt.le]

theorem Pt.eq_iff (ha : a.Ok) (hb : b.Ok) : a.eq b = true ↔ a.toRat = b.toRat := by
  unfold Pt.toRat
  have h1 : (0 : ℚ) < a.den := by exact_mod_cast ha
  have h2 : (0 : ℚ) < b.den := by exact_mod_cast hb
  rw [div_eq_div_iff h1.ne' h2.ne']
  simp only [Pt.eq, decide_eq_true_eq]
  constructor <;> intro h <;> exact_mod_cast h

theorem Pt.lt_false_iff (ha : a.Ok) (hb : b.Ok) : a.lt b = false ↔ b.toRat ≤ a.toRat := by
  rw [Bool.eq_false_iff, ne_eq, Pt.lt_iff ha hb, not_lt]

theorem Pt.max_ok (ha : a.Ok) (hb : b.Ok) : (a.max b).Ok := by
  unfold Pt.max; split <;> assumption

theorem Pt.min_ok (ha : a.Ok) (hb : b.Ok) : (a.min b).Ok := by
  unfold Pt.min; split <;> assumption

theorem Pt.mid_ok (ha : a.Ok) (hb : b.Ok) : (a.mid b).Ok := by
  unfold Pt.mid Pt.Ok at *
  simp only
  positivity

theorem Pt.max_toRat (ha : a.Ok) (hb : b.Ok) : (a.max b).toRat = Max.max a.toRat b.toRat := by
  unfold Pt.max
  by_cases h : a.lt b = true
  · rw [if_pos h]
    exact ((max_eq_right ((Pt.lt_iff ha hb).mp h).le).symm)
  · rw [if_neg h]
    have h' : a.lt b = false := by simpa using h
    exact ((max_eq_left ((Pt.lt_false_iff ha hb).mp h')).symm)

theorem Pt.min_toRat (ha : a.Ok) (hb : b.Ok) : (a.min b).toRat = Min.min a.toRat b.toRat := by
  unfold Pt.min
  by_cases h : a.lt b = true
  · rw [if_pos h]
    exact ((min_eq_left ((Pt.lt_iff ha hb).mp h).le).symm)
  · rw [if_neg h]
    have h' : a.lt b = false := by simpa using h
    exact ((min_eq_right ((Pt.lt_false_iff ha hb).mp h')).symm)

theorem Pt.mid_toRat (ha : a.Ok) (hb : b.Ok) : (a.mid b).toRat = (a.toRat + b.toRat) / 2 := by
  unfold Pt.mid Pt.toRat
  have h1 : (a.den : ℚ) ≠ 0 := by have : (0 : ℚ) < a.den := by exact_mod_cast ha
                                  exact this.ne'
  have h2 : (b.den : ℚ) ≠ 0 := by have : (0 : ℚ) < b.den := by exact_mod_cast hb
                                  exact this.ne'
  push_cast
  field_simp

end CatalanCore.Uniform.Content.Generic.UR.IntEval
