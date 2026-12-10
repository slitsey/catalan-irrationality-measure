module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.ZeroReflection

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Complex CatalanMeasure.Parametric

/-- Exponentiating the shared zero reflection constants gives the physical gap characters. -/
theorem zero_reflection_character {P : Parameters} (C : Curve P) (j : ℕ) (a : Fin 4) :
    Complex.exp (((P.n0 * j : ℝ) : ℂ) * zeroReflection C a) =
      (![gapPhase C j, gapPhase C j, (gapPhase C j)⁻¹ ^ 2, 1] : Fin 4 → ℂ) a := by
  let X : ℂ := ((-(P.n0 * j : ℝ) * (C.g 2 ((1 + C.m₁) / 2)).im : ℝ) : ℂ) * I
  let T : ℂ := (((2 * (P.n0 * j : ℝ) * Real.pi : ℝ) : ℂ)) * I
  have hgap : gapPhase C j = Complex.exp X := by
    unfold gapPhase
    congr 1
    dsimp [X]
    push_cast
    ring
  have hT : Complex.exp T = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨((P.n0 * j : ℕ) : ℤ), ?_⟩
    dsimp [T]
    push_cast
    ring
  have hnegT : Complex.exp (-T) = 1 := by rw [Complex.exp_neg, hT, inv_one]
  fin_cases a
  · rw [hgap]
    congr 1
    dsimp [zeroReflection, X]
    push_cast
    ring
  · rw [hgap]
    congr 1
    dsimp [zeroReflection, X]
    push_cast
    ring
  · change Complex.exp (((P.n0 * j : ℝ) : ℂ) * zeroReflection C 2) = (gapPhase C j)⁻¹ ^ 2
    have heq : (((P.n0 * j : ℝ) : ℂ) * zeroReflection C 2) = -2 * X + T := by
      dsimp [zeroReflection, X, T]
      push_cast
      ring
    rw [heq, Complex.exp_add, hT, mul_one, hgap, ← Complex.exp_neg, ← Complex.exp_natCast_mul]
    congr 1
    ring
  · change Complex.exp (((P.n0 * j : ℝ) : ℂ) * zeroReflection C 3) = 1
    have heq : (((P.n0 * j : ℝ) : ℂ) * zeroReflection C 3) = -T := by
      dsimp [zeroReflection, T]
      push_cast
      ring
    rw [heq]
    exact hnegT

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
